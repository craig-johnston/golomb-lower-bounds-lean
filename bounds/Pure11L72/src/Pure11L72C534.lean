import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t215335 : CertTree := (.conflictDup 1 3 8 10)
theorem t215335_ok : checkTreeNode 11 72 14 [2,1,13,5,4,7,12,10,8,6] [] [] t215335 = true := by
  decide +kernel
def t215334 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215334_ok : checkTreeNode 11 72 14 [2,1,0,5,4,7,12,10,8,6] [13] [] t215334 = true := by
  decide +kernel
def t197821 : CertTree := (.branch false t215334 [(2,t215335)])
theorem t197821_ok : checkTreeNode 11 72 13 [2,1,0,5,4,7,12,10,8,6] [] [] t197821 = true := by
  dsimp only [t197821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215334_ok,t215335_ok]
  decide +kernel
def t197820 : CertTree := (.conflictDup 0 5 7 10)
theorem t197820_ok : checkTreeNode 11 72 13 [2,1,12,5,4,7,0,10,8,6] [] [] t197820 = true := by
  decide +kernel
def t197819 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t197819_ok : checkTreeNode 11 72 13 [2,1,0,5,4,7,0,10,8,6] [12] [] t197819 = true := by
  decide +kernel
def t197818 : CertTree := (.conflictDup 3 7 7 10)
theorem t197818_ok : checkTreeNode 11 72 13 [2,1,0,5,4,7,10,12,8,6] [] [] t197818 = true := by
  decide +kernel
def t197817 : CertTree := (.conflictDup 2 4 5 7)
theorem t197817_ok : checkTreeNode 11 72 13 [2,1,12,5,4,7,10,0,8,6] [] [] t197817 = true := by
  decide +kernel
def t197816 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197816_ok : checkTreeNode 11 72 13 [2,1,0,5,4,7,10,0,8,6] [12] [] t197816 = true := by
  decide +kernel
def t169779 : CertTree := (.conflictDup 5 7 7 10)
theorem t169779_ok : checkTreeNode 11 72 12 [2,1,0,5,4,11,10,8,7,6] [] [] t169779 = true := by
  decide +kernel
def t169778 : CertTree := (.conflictDup 1 5 7 10)
theorem t169778_ok : checkTreeNode 11 72 12 [2,1,11,5,4,0,10,8,7,6] [] [] t169778 = true := by
  decide +kernel
def t169777 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169777_ok : checkTreeNode 11 72 12 [2,1,0,5,4,0,10,8,7,6] [11] [] t169777 = true := by
  decide +kernel
def t169776 : CertTree := (.conflictDup 5 7 7 10)
theorem t169776_ok : checkTreeNode 11 72 12 [2,1,0,5,4,10,11,8,7,6] [] [] t169776 = true := by
  decide +kernel
def t169775 : CertTree := (.conflictDup 1 5 7 10)
theorem t169775_ok : checkTreeNode 11 72 12 [2,1,11,5,4,10,0,8,7,6] [] [] t169775 = true := by
  decide +kernel
def t169774 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t169774_ok : checkTreeNode 11 72 12 [2,1,0,5,4,10,0,8,7,6] [11] [] t169774 = true := by
  decide +kernel
def t169773 : CertTree := (.conflictDup 4 7 7 10)
theorem t169773_ok : checkTreeNode 11 72 12 [2,1,0,5,4,11,8,10,7,6] [] [] t169773 = true := by
  decide +kernel
def t169772 : CertTree := (.conflictDup 0 5 7 10)
theorem t169772_ok : checkTreeNode 11 72 12 [2,1,11,5,4,0,8,10,7,6] [] [] t169772 = true := by
  decide +kernel
def t169771 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169771_ok : checkTreeNode 11 72 12 [2,1,0,5,4,0,8,10,7,6] [11] [] t169771 = true := by
  decide +kernel
def t169770 : CertTree := (.conflictDup 5 7 7 9)
theorem t169770_ok : checkTreeNode 11 72 12 [2,1,0,5,4,10,8,11,7,6] [] [] t169770 = true := by
  decide +kernel
def t169769 : CertTree := (.conflictDup 0 3 4 6)
theorem t169769_ok : checkTreeNode 11 72 12 [2,1,11,5,4,10,8,0,7,6] [] [] t169769 = true := by
  decide +kernel
def t169768 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t169768_ok : checkTreeNode 11 72 12 [2,1,0,5,4,10,8,0,7,6] [11] [] t169768 = true := by
  decide +kernel
def t169767 : CertTree := (.conflictDup 5 7 7 9)
theorem t169767_ok : checkTreeNode 11 72 12 [2,1,0,5,4,8,10,11,7,6] [] [] t169767 = true := by
  decide +kernel
def t169766 : CertTree := (.conflictDup 1 3 4 6)
theorem t169766_ok : checkTreeNode 11 72 12 [2,1,11,5,4,8,10,0,7,6] [] [] t169766 = true := by
  decide +kernel
def t169765 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t169765_ok : checkTreeNode 11 72 12 [2,1,0,5,4,8,10,0,7,6] [11] [] t169765 = true := by
  decide +kernel
def t169764 : CertTree := (.conflictDup 5 7 7 10)
theorem t169764_ok : checkTreeNode 11 72 12 [2,1,0,5,4,11,10,7,8,6] [] [] t169764 = true := by
  decide +kernel
def t169763 : CertTree := (.conflictDup 0 3 8 10)
theorem t169763_ok : checkTreeNode 11 72 12 [2,1,11,5,4,0,10,7,8,6] [] [] t169763 = true := by
  decide +kernel
def t169762 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169762_ok : checkTreeNode 11 72 12 [2,1,0,5,4,0,10,7,8,6] [11] [] t169762 = true := by
  decide +kernel
def t169761 : CertTree := (.conflictDup 4 7 7 10)
theorem t169761_ok : checkTreeNode 11 72 12 [2,1,0,5,4,11,8,7,10,6] [] [] t169761 = true := by
  decide +kernel
def t169760 : CertTree := (.conflictDup 2 4 8 10)
theorem t169760_ok : checkTreeNode 11 72 12 [2,1,11,5,4,0,8,7,10,6] [] [] t169760 = true := by
  decide +kernel
def t169759 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169759_ok : checkTreeNode 11 72 12 [2,1,0,5,4,0,8,7,10,6] [11] [] t169759 = true := by
  decide +kernel
def t169758 : CertTree := (.conflictDup 5 7 7 9)
theorem t169758_ok : checkTreeNode 11 72 12 [2,1,0,5,4,11,7,10,8,6] [] [] t169758 = true := by
  decide +kernel
def t169757 : CertTree := (.conflictDup 0 3 8 10)
theorem t169757_ok : checkTreeNode 11 72 12 [2,1,11,5,4,0,7,10,8,6] [] [] t169757 = true := by
  decide +kernel
def t169756 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169756_ok : checkTreeNode 11 72 12 [2,1,0,5,4,0,7,10,8,6] [11] [] t169756 = true := by
  decide +kernel
def t169755 : CertTree := (.branch false t197819 [(2,t197820),(6,t197821)])
theorem t169755_ok : checkTreeNode 11 72 12 [2,1,0,5,4,7,0,10,8,6] [] [] t169755 = true := by
  dsimp only [t169755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197819_ok,t197820_ok,t197821_ok]
  decide +kernel
def t169754 : CertTree := (.branch false t197816 [(2,t197817),(7,t197818)])
theorem t169754_ok : checkTreeNode 11 72 12 [2,1,0,5,4,7,10,0,8,6] [] [] t169754 = true := by
  dsimp only [t169754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197816_ok,t197817_ok,t197818_ok]
  decide +kernel
def t169753 : CertTree := (.conflictDup 5 7 7 10)
theorem t169753_ok : checkTreeNode 11 72 12 [2,1,0,5,4,11,10,8,6,7] [] [] t169753 = true := by
  decide +kernel
def t169752 : CertTree := (.conflictDup 1 5 7 10)
theorem t169752_ok : checkTreeNode 11 72 12 [2,1,11,5,4,0,10,8,6,7] [] [] t169752 = true := by
  decide +kernel
def t169751 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169751_ok : checkTreeNode 11 72 12 [2,1,0,5,4,0,10,8,6,7] [11] [] t169751 = true := by
  decide +kernel
def t169750 : CertTree := (.conflictDup 4 7 7 10)
theorem t169750_ok : checkTreeNode 11 72 12 [2,1,0,5,4,11,8,10,6,7] [] [] t169750 = true := by
  decide +kernel
def t169749 : CertTree := (.conflictDup 0 5 7 10)
theorem t169749_ok : checkTreeNode 11 72 12 [2,1,11,5,4,0,8,10,6,7] [] [] t169749 = true := by
  decide +kernel
def t169748 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169748_ok : checkTreeNode 11 72 12 [2,1,0,5,4,0,8,10,6,7] [11] [] t169748 = true := by
  decide +kernel
def t169747 : CertTree := (.conflictDup 3 6 6 8)
theorem t169747_ok : checkTreeNode 11 72 12 [2,1,0,5,4,10,8,11,6,7] [] [] t169747 = true := by
  decide +kernel
def t169746 : CertTree := (.conflictDup 0 3 4 6)
theorem t169746_ok : checkTreeNode 11 72 12 [2,1,11,5,4,10,8,0,6,7] [] [] t169746 = true := by
  decide +kernel
def t169745 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t169745_ok : checkTreeNode 11 72 12 [2,1,0,5,4,10,8,0,6,7] [11] [] t169745 = true := by
  decide +kernel
def t169744 : CertTree := (.conflictDup 4 7 7 10)
theorem t169744_ok : checkTreeNode 11 72 12 [2,1,0,5,4,8,11,10,6,7] [] [] t169744 = true := by
  decide +kernel
def t169743 : CertTree := (.conflictDup 0 5 7 10)
theorem t169743_ok : checkTreeNode 11 72 12 [2,1,11,5,4,8,0,10,6,7] [] [] t169743 = true := by
  decide +kernel
def t169742 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t169742_ok : checkTreeNode 11 72 12 [2,1,0,5,4,8,0,10,6,7] [11] [] t169742 = true := by
  decide +kernel
def t169741 : CertTree := (.conflictDup 3 6 7 9)
theorem t169741_ok : checkTreeNode 11 72 12 [2,1,0,5,4,8,10,11,6,7] [] [] t169741 = true := by
  decide +kernel
def t169740 : CertTree := (.conflictDup 1 3 4 6)
theorem t169740_ok : checkTreeNode 11 72 12 [2,1,11,5,4,8,10,0,6,7] [] [] t169740 = true := by
  decide +kernel
def t169739 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t169739_ok : checkTreeNode 11 72 12 [2,1,0,5,4,8,10,0,6,7] [11] [] t169739 = true := by
  decide +kernel
def t169738 : CertTree := (.conflictDup 5 7 7 10)
theorem t169738_ok : checkTreeNode 11 72 12 [2,1,0,5,4,11,10,7,6,8] [] [] t169738 = true := by
  decide +kernel
def t169737 : CertTree := (.conflictDup 0 3 8 10)
theorem t169737_ok : checkTreeNode 11 72 12 [2,1,11,5,4,0,10,7,6,8] [] [] t169737 = true := by
  decide +kernel
def t169736 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169736_ok : checkTreeNode 11 72 12 [2,1,0,5,4,0,10,7,6,8] [11] [] t169736 = true := by
  decide +kernel
def t169735 : CertTree := (.conflictDup 4 6 8 10)
theorem t169735_ok : checkTreeNode 11 72 12 [2,1,0,5,4,11,10,6,8,7] [] [] t169735 = true := by
  decide +kernel
def t169734 : CertTree := (.conflictDup 1 5 7 10)
theorem t169734_ok : checkTreeNode 11 72 12 [2,1,11,5,4,0,10,6,8,7] [] [] t169734 = true := by
  decide +kernel
def t169733 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169733_ok : checkTreeNode 11 72 12 [2,1,0,5,4,0,10,6,8,7] [11] [] t169733 = true := by
  decide +kernel
def t169732 : CertTree := (.conflictDup 4 6 8 10)
theorem t169732_ok : checkTreeNode 11 72 12 [2,1,0,5,4,11,10,6,7,8] [] [] t169732 = true := by
  decide +kernel
def t169731 : CertTree := (.conflictDup 1 5 7 10)
theorem t169731_ok : checkTreeNode 11 72 12 [2,1,11,5,4,0,10,6,7,8] [] [] t169731 = true := by
  decide +kernel
def t169730 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169730_ok : checkTreeNode 11 72 12 [2,1,0,5,4,0,10,6,7,8] [11] [] t169730 = true := by
  decide +kernel
def t169729 : CertTree := (.conflictDup 5 7 7 10)
theorem t169729_ok : checkTreeNode 11 72 12 [2,1,0,5,4,10,11,6,7,8] [] [] t169729 = true := by
  decide +kernel
def t169728 : CertTree := (.conflictDup 1 5 7 10)
theorem t169728_ok : checkTreeNode 11 72 12 [2,1,11,5,4,10,0,6,7,8] [] [] t169728 = true := by
  decide +kernel
def t169727 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t169727_ok : checkTreeNode 11 72 12 [2,1,0,5,4,10,0,6,7,8] [11] [] t169727 = true := by
  decide +kernel
def t133195 : CertTree := (.branch false t169777 [(2,t169778),(5,t169779)])
theorem t133195_ok : checkTreeNode 11 72 11 [2,1,0,5,4,0,10,8,7,6] [] [] t133195 = true := by
  dsimp only [t133195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169777_ok,t169778_ok,t169779_ok]
  decide +kernel
def t133194 : CertTree := (.branch false t169774 [(2,t169775),(6,t169776)])
theorem t133194_ok : checkTreeNode 11 72 11 [2,1,0,5,4,10,0,8,7,6] [] [] t133194 = true := by
  dsimp only [t133194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169774_ok,t169775_ok,t169776_ok]
  decide +kernel
def t133193 : CertTree := (.conflictDup 0 3 8 10)
theorem t133193_ok : checkTreeNode 11 72 11 [2,1,10,5,4,0,0,8,7,6] [] [] t133193 = true := by
  decide +kernel
def t133192 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t133192_ok : checkTreeNode 11 72 11 [2,1,0,5,4,0,0,8,7,6] [10] [] t133192 = true := by
  decide +kernel
def t133191 : CertTree := (.branch false t169771 [(2,t169772),(5,t169773)])
theorem t133191_ok : checkTreeNode 11 72 11 [2,1,0,5,4,0,8,10,7,6] [] [] t133191 = true := by
  dsimp only [t133191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169771_ok,t169772_ok,t169773_ok]
  decide +kernel
def t133190 : CertTree := (.branch false t169768 [(2,t169769),(7,t169770)])
theorem t133190_ok : checkTreeNode 11 72 11 [2,1,0,5,4,10,8,0,7,6] [] [] t133190 = true := by
  dsimp only [t133190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169768_ok,t169769_ok,t169770_ok]
  decide +kernel
def t133189 : CertTree := (.conflictDup 0 3 8 10)
theorem t133189_ok : checkTreeNode 11 72 11 [2,1,10,5,4,0,8,0,7,6] [] [] t133189 = true := by
  decide +kernel
def t133188 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t133188_ok : checkTreeNode 11 72 11 [2,1,0,5,4,0,8,0,7,6] [10] [] t133188 = true := by
  decide +kernel
def t133187 : CertTree := (.conflictDup 3 6 7 9)
theorem t133187_ok : checkTreeNode 11 72 11 [2,1,0,5,4,8,0,10,7,6] [] [] t133187 = true := by
  decide +kernel
def t133186 : CertTree := (.branch false t169765 [(2,t169766),(7,t169767)])
theorem t133186_ok : checkTreeNode 11 72 11 [2,1,0,5,4,8,10,0,7,6] [] [] t133186 = true := by
  dsimp only [t133186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169765_ok,t169766_ok,t169767_ok]
  decide +kernel
def t133185 : CertTree := (.conflictDup 0 3 8 10)
theorem t133185_ok : checkTreeNode 11 72 11 [2,1,10,5,4,8,0,0,7,6] [] [] t133185 = true := by
  decide +kernel
def t133184 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t133184_ok : checkTreeNode 11 72 11 [2,1,0,5,4,8,0,0,7,6] [10] [] t133184 = true := by
  decide +kernel
def t133183 : CertTree := (.branch false t169762 [(2,t169763),(5,t169764)])
theorem t133183_ok : checkTreeNode 11 72 11 [2,1,0,5,4,0,10,7,8,6] [] [] t133183 = true := by
  dsimp only [t133183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169762_ok,t169763_ok,t169764_ok]
  decide +kernel
def t133182 : CertTree := (.conflictDup 4 6 8 10)
theorem t133182_ok : checkTreeNode 11 72 11 [2,1,0,5,4,10,0,7,8,6] [] [] t133182 = true := by
  decide +kernel
def t133181 : CertTree := (.conflictDup 2 4 7 9)
theorem t133181_ok : checkTreeNode 11 72 11 [2,1,10,5,4,0,0,7,8,6] [] [] t133181 = true := by
  decide +kernel
def t133180 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t133180_ok : checkTreeNode 11 72 11 [2,1,0,5,4,0,0,7,8,6] [10] [] t133180 = true := by
  decide +kernel
def t133179 : CertTree := (.branch false t169759 [(2,t169760),(5,t169761)])
theorem t133179_ok : checkTreeNode 11 72 11 [2,1,0,5,4,0,8,7,10,6] [] [] t133179 = true := by
  dsimp only [t133179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169759_ok,t169760_ok,t169761_ok]
  decide +kernel
def t133178 : CertTree := (.dual 9 [(1,p 0x54a4a0524e2c518828c2)] [])
theorem t133178_ok : checkTreeNode 11 72 11 [2,1,0,5,4,10,8,7,0,6] [] [] t133178 = true := by
  decide +kernel
def t133177 : CertTree := (.conflictDup 2 4 6 8)
theorem t133177_ok : checkTreeNode 11 72 11 [2,1,10,5,4,0,8,7,0,6] [] [] t133177 = true := by
  decide +kernel
def t133176 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t133176_ok : checkTreeNode 11 72 11 [2,1,0,5,4,0,8,7,0,6] [10] [] t133176 = true := by
  decide +kernel
def t133175 : CertTree := (.conflictDup 3 6 7 9)
theorem t133175_ok : checkTreeNode 11 72 11 [2,1,0,5,4,8,0,7,10,6] [] [] t133175 = true := by
  decide +kernel
def t133174 : CertTree := (.conflictDup 3 6 6 8)
theorem t133174_ok : checkTreeNode 11 72 11 [2,1,0,5,4,8,10,7,0,6] [] [] t133174 = true := by
  decide +kernel
def t133173 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t133173_ok : checkTreeNode 11 72 11 [2,1,10,5,4,8,0,7,0,6] [] [] t133173 = true := by
  decide +kernel
def t133172 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t133172_ok : checkTreeNode 11 72 11 [2,1,0,5,4,8,0,7,0,6] [10] [] t133172 = true := by
  decide +kernel
def t133171 : CertTree := (.branch false t169756 [(2,t169757),(5,t169758)])
theorem t133171_ok : checkTreeNode 11 72 11 [2,1,0,5,4,0,7,10,8,6] [] [] t133171 = true := by
  dsimp only [t133171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169756_ok,t169757_ok,t169758_ok]
  decide +kernel
def t133170 : CertTree := (.conflictDup 4 6 8 10)
theorem t133170_ok : checkTreeNode 11 72 11 [2,1,0,5,4,10,7,0,8,6] [] [] t133170 = true := by
  decide +kernel
def t133169 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t133169_ok : checkTreeNode 11 72 11 [2,1,10,5,4,0,7,0,8,6] [] [] t133169 = true := by
  decide +kernel
def t133168 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t133168_ok : checkTreeNode 11 72 11 [2,1,0,5,4,0,7,0,8,6] [10] [] t133168 = true := by
  decide +kernel
def t133167 : CertTree := (.advance 4 6 t169755)
theorem t133167_ok : checkTreeNode 11 72 11 [2,1,0,5,4,7,0,10,8,6] [] [] t133167 = true := by
  dsimp only [t133167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169755_ok]
  decide +kernel
def t133166 : CertTree := (.advance 4 6 t169754)
theorem t133166_ok : checkTreeNode 11 72 11 [2,1,0,5,4,7,10,0,8,6] [] [] t133166 = true := by
  dsimp only [t133166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169754_ok]
  decide +kernel
def t133165 : CertTree := (.conflictDup 1 3 4 6)
theorem t133165_ok : checkTreeNode 11 72 11 [2,1,10,5,4,7,0,0,8,6] [] [] t133165 = true := by
  decide +kernel
def t133164 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t133164_ok : checkTreeNode 11 72 11 [2,1,0,5,4,7,0,0,8,6] [10] [] t133164 = true := by
  decide +kernel
def t133163 : CertTree := (.branch false t169751 [(2,t169752),(5,t169753)])
theorem t133163_ok : checkTreeNode 11 72 11 [2,1,0,5,4,0,10,8,6,7] [] [] t133163 = true := by
  dsimp only [t133163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169751_ok,t169752_ok,t169753_ok]
  decide +kernel
def t133162 : CertTree := (.conflictDup 4 6 7 9)
theorem t133162_ok : checkTreeNode 11 72 11 [2,1,0,5,4,10,0,8,6,7] [] [] t133162 = true := by
  decide +kernel
def t133161 : CertTree := (.conflictDup 0 3 8 10)
theorem t133161_ok : checkTreeNode 11 72 11 [2,1,10,5,4,0,0,8,6,7] [] [] t133161 = true := by
  decide +kernel
def t133160 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t133160_ok : checkTreeNode 11 72 11 [2,1,0,5,4,0,0,8,6,7] [10] [] t133160 = true := by
  decide +kernel
def t133159 : CertTree := (.branch false t169748 [(2,t169749),(5,t169750)])
theorem t133159_ok : checkTreeNode 11 72 11 [2,1,0,5,4,0,8,10,6,7] [] [] t133159 = true := by
  dsimp only [t133159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169748_ok,t169749_ok,t169750_ok]
  decide +kernel
def t133158 : CertTree := (.branch false t169745 [(2,t169746),(7,t169747)])
theorem t133158_ok : checkTreeNode 11 72 11 [2,1,0,5,4,10,8,0,6,7] [] [] t133158 = true := by
  dsimp only [t133158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169745_ok,t169746_ok,t169747_ok]
  decide +kernel
def t133157 : CertTree := (.conflictDup 0 3 8 10)
theorem t133157_ok : checkTreeNode 11 72 11 [2,1,10,5,4,0,8,0,6,7] [] [] t133157 = true := by
  decide +kernel
def t133156 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t133156_ok : checkTreeNode 11 72 11 [2,1,0,5,4,0,8,0,6,7] [10] [] t133156 = true := by
  decide +kernel
def t133155 : CertTree := (.branch false t169742 [(2,t169743),(6,t169744)])
theorem t133155_ok : checkTreeNode 11 72 11 [2,1,0,5,4,8,0,10,6,7] [] [] t133155 = true := by
  dsimp only [t133155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169742_ok,t169743_ok,t169744_ok]
  decide +kernel
def t133154 : CertTree := (.branch false t169739 [(2,t169740),(7,t169741)])
theorem t133154_ok : checkTreeNode 11 72 11 [2,1,0,5,4,8,10,0,6,7] [] [] t133154 = true := by
  dsimp only [t133154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169739_ok,t169740_ok,t169741_ok]
  decide +kernel
def t133153 : CertTree := (.conflictDup 0 3 8 10)
theorem t133153_ok : checkTreeNode 11 72 11 [2,1,10,5,4,8,0,0,6,7] [] [] t133153 = true := by
  decide +kernel
def t133152 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t133152_ok : checkTreeNode 11 72 11 [2,1,0,5,4,8,0,0,6,7] [10] [] t133152 = true := by
  decide +kernel
def t133151 : CertTree := (.branch false t169736 [(2,t169737),(5,t169738)])
theorem t133151_ok : checkTreeNode 11 72 11 [2,1,0,5,4,0,10,7,6,8] [] [] t133151 = true := by
  dsimp only [t133151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169736_ok,t169737_ok,t169738_ok]
  decide +kernel
def t133150 : CertTree := (.conflictDup 4 6 8 10)
theorem t133150_ok : checkTreeNode 11 72 11 [2,1,0,5,4,10,0,7,6,8] [] [] t133150 = true := by
  decide +kernel
def t133149 : CertTree := (.conflictDup 0 3 7 9)
theorem t133149_ok : checkTreeNode 11 72 11 [2,1,10,5,4,0,0,7,6,8] [] [] t133149 = true := by
  decide +kernel
def t133148 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t133148_ok : checkTreeNode 11 72 11 [2,1,0,5,4,0,0,7,6,8] [10] [] t133148 = true := by
  decide +kernel
def t133147 : CertTree := (.branch false t169733 [(2,t169734),(5,t169735)])
theorem t133147_ok : checkTreeNode 11 72 11 [2,1,0,5,4,0,10,6,8,7] [] [] t133147 = true := by
  dsimp only [t133147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169733_ok,t169734_ok,t169735_ok]
  decide +kernel
def t133146 : CertTree := (.conflictDup 4 6 7 9)
theorem t133146_ok : checkTreeNode 11 72 11 [2,1,0,5,4,10,0,6,8,7] [] [] t133146 = true := by
  decide +kernel
def t133145 : CertTree := (.conflictDup 2 4 8 10)
theorem t133145_ok : checkTreeNode 11 72 11 [2,1,10,5,4,0,0,6,8,7] [] [] t133145 = true := by
  decide +kernel
def t133144 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t133144_ok : checkTreeNode 11 72 11 [2,1,0,5,4,0,0,6,8,7] [10] [] t133144 = true := by
  decide +kernel
def t133143 : CertTree := (.branch false t169730 [(2,t169731),(5,t169732)])
theorem t133143_ok : checkTreeNode 11 72 11 [2,1,0,5,4,0,10,6,7,8] [] [] t133143 = true := by
  dsimp only [t133143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169730_ok,t169731_ok,t169732_ok]
  decide +kernel
def t133142 : CertTree := (.branch false t169727 [(2,t169728),(6,t169729)])
theorem t133142_ok : checkTreeNode 11 72 11 [2,1,0,5,4,10,0,6,7,8] [] [] t133142 = true := by
  dsimp only [t133142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169727_ok,t169728_ok,t169729_ok]
  decide +kernel
def t133141 : CertTree := (.conflictDup 2 4 8 10)
theorem t133141_ok : checkTreeNode 11 72 11 [2,1,10,5,4,0,0,6,7,8] [] [] t133141 = true := by
  decide +kernel
def t133140 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t133140_ok : checkTreeNode 11 72 11 [2,1,0,5,4,0,0,6,7,8] [10] [] t133140 = true := by
  decide +kernel
def t93532 : CertTree := (.branch false t133192 [(2,t133193),(5,t133194),(6,t133195)])
theorem t93532_ok : checkTreeNode 11 72 10 [2,1,0,5,4,0,0,8,7,6] [] [] t93532 = true := by
  dsimp only [t93532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133192_ok,t133193_ok,t133194_ok,t133195_ok]
  decide +kernel
def t93531 : CertTree := (.branch false t133188 [(2,t133189),(5,t133190),(7,t133191)])
theorem t93531_ok : checkTreeNode 11 72 10 [2,1,0,5,4,0,8,0,7,6] [] [] t93531 = true := by
  dsimp only [t93531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133188_ok,t133189_ok,t133190_ok,t133191_ok]
  decide +kernel
def t93530 : CertTree := (.branch false t133184 [(2,t133185),(6,t133186),(7,t133187)])
theorem t93530_ok : checkTreeNode 11 72 10 [2,1,0,5,4,8,0,0,7,6] [] [] t93530 = true := by
  dsimp only [t93530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133184_ok,t133185_ok,t133186_ok,t133187_ok]
  decide +kernel
def t93529 : CertTree := (.branch false t133180 [(2,t133181),(5,t133182),(6,t133183)])
theorem t93529_ok : checkTreeNode 11 72 10 [2,1,0,5,4,0,0,7,8,6] [] [] t93529 = true := by
  dsimp only [t93529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133180_ok,t133181_ok,t133182_ok,t133183_ok]
  decide +kernel
def t93528 : CertTree := (.branch false t133176 [(2,t133177),(5,t133178),(8,t133179)])
theorem t93528_ok : checkTreeNode 11 72 10 [2,1,0,5,4,0,8,7,0,6] [] [] t93528 = true := by
  dsimp only [t93528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133176_ok,t133177_ok,t133178_ok,t133179_ok]
  decide +kernel
def t93527 : CertTree := (.branch false t133172 [(2,t133173),(6,t133174),(8,t133175)])
theorem t93527_ok : checkTreeNode 11 72 10 [2,1,0,5,4,8,0,7,0,6] [] [] t93527 = true := by
  dsimp only [t93527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133172_ok,t133173_ok,t133174_ok,t133175_ok]
  decide +kernel
def t93526 : CertTree := (.branch false t133168 [(2,t133169),(5,t133170),(7,t133171)])
theorem t93526_ok : checkTreeNode 11 72 10 [2,1,0,5,4,0,7,0,8,6] [] [] t93526 = true := by
  dsimp only [t93526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133168_ok,t133169_ok,t133170_ok,t133171_ok]
  decide +kernel
def t93525 : CertTree := (.branch false t133164 [(2,t133165),(6,t133166),(7,t133167)])
theorem t93525_ok : checkTreeNode 11 72 10 [2,1,0,5,4,7,0,0,8,6] [] [] t93525 = true := by
  dsimp only [t93525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133164_ok,t133165_ok,t133166_ok,t133167_ok]
  decide +kernel
def t93524 : CertTree := (.branch false t133160 [(2,t133161),(5,t133162),(6,t133163)])
theorem t93524_ok : checkTreeNode 11 72 10 [2,1,0,5,4,0,0,8,6,7] [] [] t93524 = true := by
  dsimp only [t93524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133160_ok,t133161_ok,t133162_ok,t133163_ok]
  decide +kernel
def t93523 : CertTree := (.branch false t133156 [(2,t133157),(5,t133158),(7,t133159)])
theorem t93523_ok : checkTreeNode 11 72 10 [2,1,0,5,4,0,8,0,6,7] [] [] t93523 = true := by
  dsimp only [t93523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133156_ok,t133157_ok,t133158_ok,t133159_ok]
  decide +kernel
def t93522 : CertTree := (.branch false t133152 [(2,t133153),(6,t133154),(7,t133155)])
theorem t93522_ok : checkTreeNode 11 72 10 [2,1,0,5,4,8,0,0,6,7] [] [] t93522 = true := by
  dsimp only [t93522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133152_ok,t133153_ok,t133154_ok,t133155_ok]
  decide +kernel
def t93521 : CertTree := (.branch false t133148 [(2,t133149),(5,t133150),(6,t133151)])
theorem t93521_ok : checkTreeNode 11 72 10 [2,1,0,5,4,0,0,7,6,8] [] [] t93521 = true := by
  dsimp only [t93521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133148_ok,t133149_ok,t133150_ok,t133151_ok]
  decide +kernel
def t93520 : CertTree := (.branch false t133144 [(2,t133145),(5,t133146),(6,t133147)])
theorem t93520_ok : checkTreeNode 11 72 10 [2,1,0,5,4,0,0,6,8,7] [] [] t93520 = true := by
  dsimp only [t93520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133144_ok,t133145_ok,t133146_ok,t133147_ok]
  decide +kernel
def t93519 : CertTree := (.branch false t133140 [(2,t133141),(5,t133142),(6,t133143)])
theorem t93519_ok : checkTreeNode 11 72 10 [2,1,0,5,4,0,0,6,7,8] [] [] t93519 = true := by
  dsimp only [t93519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133140_ok,t133141_ok,t133142_ok,t133143_ok]
  decide +kernel
def t56649 : CertTree := (.advance 3 5 t93532)
theorem t56649_ok : checkTreeNode 11 72 9 [2,1,0,5,4,0,0,8,7,6] [] [] t56649 = true := by
  dsimp only [t56649, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93532_ok]
  decide +kernel
def t56648 : CertTree := (.advance 3 5 t93531)
theorem t56648_ok : checkTreeNode 11 72 9 [2,1,0,5,4,0,8,0,7,6] [] [] t56648 = true := by
  dsimp only [t56648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93531_ok]
  decide +kernel
def t56647 : CertTree := (.advance 3 5 t93530)
theorem t56647_ok : checkTreeNode 11 72 9 [2,1,0,5,4,8,0,0,7,6] [] [] t56647 = true := by
  dsimp only [t56647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93530_ok]
  decide +kernel
def t56646 : CertTree := (.conflictDup 2 4 8 10)
theorem t56646_ok : checkTreeNode 11 72 9 [2,1,8,5,4,0,0,0,7,6] [] [] t56646 = true := by
  decide +kernel
def t56645 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t56645_ok : checkTreeNode 11 72 9 [2,1,0,5,4,0,0,0,7,6] [8] [] t56645 = true := by
  decide +kernel
def t56644 : CertTree := (.advance 3 5 t93529)
theorem t56644_ok : checkTreeNode 11 72 9 [2,1,0,5,4,0,0,7,8,6] [] [] t56644 = true := by
  dsimp only [t56644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93529_ok]
  decide +kernel
def t56643 : CertTree := (.advance 3 5 t93528)
theorem t56643_ok : checkTreeNode 11 72 9 [2,1,0,5,4,0,8,7,0,6] [] [] t56643 = true := by
  dsimp only [t56643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93528_ok]
  decide +kernel
def t56642 : CertTree := (.advance 3 5 t93527)
theorem t56642_ok : checkTreeNode 11 72 9 [2,1,0,5,4,8,0,7,0,6] [] [] t56642 = true := by
  dsimp only [t56642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93527_ok]
  decide +kernel
def t56641 : CertTree := (.conflictDup 1 3 3 5)
theorem t56641_ok : checkTreeNode 11 72 9 [2,1,8,5,4,0,0,7,0,6] [] [] t56641 = true := by
  decide +kernel
def t56640 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t56640_ok : checkTreeNode 11 72 9 [2,1,0,5,4,0,0,7,0,6] [8] [] t56640 = true := by
  decide +kernel
def t56639 : CertTree := (.advance 3 5 t93526)
theorem t56639_ok : checkTreeNode 11 72 9 [2,1,0,5,4,0,7,0,8,6] [] [] t56639 = true := by
  dsimp only [t56639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93526_ok]
  decide +kernel
def t56638 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831439882c518828c2),(1,p 0x94a4318c),(2,p 0x4a52)] [])
theorem t56638_ok : checkTreeNode 11 72 9 [2,1,0,5,4,0,7,8,0,6] [] [] t56638 = true := by
  decide +kernel
def t56637 : CertTree := (.dual 11 [(1,p 0x5552907128308414420834618828c2),(1,p 0x264210),(3,p 0x4a52)] [])
theorem t56637_ok : checkTreeNode 11 72 9 [2,1,0,5,4,8,7,0,0,6] [] [] t56637 = true := by
  decide +kernel
def t56636 : CertTree := (.conflictDup 1 3 3 5)
theorem t56636_ok : checkTreeNode 11 72 9 [2,1,8,5,4,0,7,0,0,6] [] [] t56636 = true := by
  decide +kernel
def t56635 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t56635_ok : checkTreeNode 11 72 9 [2,1,0,5,4,0,7,0,0,6] [8] [] t56635 = true := by
  decide +kernel
def t56634 : CertTree := (.advance 3 5 t93525)
theorem t56634_ok : checkTreeNode 11 72 9 [2,1,0,5,4,7,0,0,8,6] [] [] t56634 = true := by
  dsimp only [t56634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93525_ok]
  decide +kernel
def t56633 : CertTree := (.dual 9998 [(833,p 0x54a4a0a92730839441c834618830c2),(4167,p 0x4a52)] [])
theorem t56633_ok : checkTreeNode 11 72 9 [2,1,0,5,4,7,0,8,0,6] [] [] t56633 = true := by
  decide +kernel
def t56632 : CertTree := (.dual 11 [(1,p 0x5552907128308414420834618828c2),(1,p 0x264210),(3,p 0x4a52)] [])
theorem t56632_ok : checkTreeNode 11 72 9 [2,1,0,5,4,7,8,0,0,6] [] [] t56632 = true := by
  decide +kernel
def t56631 : CertTree := (.conflictDup 0 3 4 6)
theorem t56631_ok : checkTreeNode 11 72 9 [2,1,8,5,4,7,0,0,0,6] [] [] t56631 = true := by
  decide +kernel
def t56630 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t56630_ok : checkTreeNode 11 72 9 [2,1,0,5,4,7,0,0,0,6] [8] [] t56630 = true := by
  decide +kernel
def t56629 : CertTree := (.advance 3 5 t93524)
theorem t56629_ok : checkTreeNode 11 72 9 [2,1,0,5,4,0,0,8,6,7] [] [] t56629 = true := by
  dsimp only [t56629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93524_ok]
  decide +kernel
def t56628 : CertTree := (.advance 3 5 t93523)
theorem t56628_ok : checkTreeNode 11 72 9 [2,1,0,5,4,0,8,0,6,7] [] [] t56628 = true := by
  dsimp only [t56628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93523_ok]
  decide +kernel
def t56627 : CertTree := (.advance 3 5 t93522)
theorem t56627_ok : checkTreeNode 11 72 9 [2,1,0,5,4,8,0,0,6,7] [] [] t56627 = true := by
  dsimp only [t56627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93522_ok]
  decide +kernel
def t56626 : CertTree := (.conflictDup 2 4 8 10)
theorem t56626_ok : checkTreeNode 11 72 9 [2,1,8,5,4,0,0,0,6,7] [] [] t56626 = true := by
  decide +kernel
def t56625 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t56625_ok : checkTreeNode 11 72 9 [2,1,0,5,4,0,0,0,6,7] [8] [] t56625 = true := by
  decide +kernel
def t56624 : CertTree := (.advance 3 5 t93521)
theorem t56624_ok : checkTreeNode 11 72 9 [2,1,0,5,4,0,0,7,6,8] [] [] t56624 = true := by
  dsimp only [t56624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93521_ok]
  decide +kernel
def t56623 : CertTree := (.dual 9999 [(690,p 0xa94a48a520528e548314398834518828c2),(344,p 0xa94a48a520528e44731439882c518828c2),(5173,p 0x5294)] [])
theorem t56623_ok : checkTreeNode 11 72 9 [2,1,0,5,4,0,8,7,6,0] [] [] t56623 = true := by
  decide +kernel
def t56622 : CertTree := (.dual 12 [(1,p 0xa94a48a520a92730839441c834618830c2)] [])
theorem t56622_ok : checkTreeNode 11 72 9 [2,1,0,5,4,8,0,7,6,0] [] [] t56622 = true := by
  decide +kernel
def t56621 : CertTree := (.conflictDup 2 4 7 9)
theorem t56621_ok : checkTreeNode 11 72 9 [2,1,8,5,4,0,0,7,6,0] [] [] t56621 = true := by
  decide +kernel
def t56620 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t56620_ok : checkTreeNode 11 72 9 [2,1,0,5,4,0,0,7,6,0] [8] [] t56620 = true := by
  decide +kernel
def t56619 : CertTree := (.advance 3 5 t93520)
theorem t56619_ok : checkTreeNode 11 72 9 [2,1,0,5,4,0,0,6,8,7] [] [] t56619 = true := by
  dsimp only [t56619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93520_ok]
  decide +kernel
def t56618 : CertTree := (.dual 9 [(1,p 0x54a4a0524e4c831439882c518828c2)] [])
theorem t56618_ok : checkTreeNode 11 72 9 [2,1,0,5,4,0,8,6,0,7] [] [] t56618 = true := by
  decide +kernel
def t56617 : CertTree := (.dual 9998 [(833,p 0x54a4a0a92730839441c834618830c2),(4167,p 0x4a52)] [])
theorem t56617_ok : checkTreeNode 11 72 9 [2,1,0,5,4,8,0,6,0,7] [] [] t56617 = true := by
  decide +kernel
def t56616 : CertTree := (.conflictDup 1 3 3 5)
theorem t56616_ok : checkTreeNode 11 72 9 [2,1,8,5,4,0,0,6,0,7] [] [] t56616 = true := by
  decide +kernel
def t56615 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t56615_ok : checkTreeNode 11 72 9 [2,1,0,5,4,0,0,6,0,7] [8] [] t56615 = true := by
  decide +kernel
def t56614 : CertTree := (.advance 3 5 t93519)
theorem t56614_ok : checkTreeNode 11 72 9 [2,1,0,5,4,0,0,6,7,8] [] [] t56614 = true := by
  dsimp only [t56614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93519_ok]
  decide +kernel
def t56613 : CertTree := (.dual 9999 [(667,p 0xa94a48a520528e4c731439882c518820c2),(666,p 0xa94a48a520528e44731439882c418820c2),(4667,p 0x5294)] [])
theorem t56613_ok : checkTreeNode 11 72 9 [2,1,0,5,4,0,8,6,7,0] [] [] t56613 = true := by
  decide +kernel
def t56612 : CertTree := (.dual 12 [(1,p 0xa94a48a520a92730839441c834618830c2)] [])
theorem t56612_ok : checkTreeNode 11 72 9 [2,1,0,5,4,8,0,6,7,0] [] [] t56612 = true := by
  decide +kernel
def t56611 : CertTree := (.conflictDup 2 4 7 9)
theorem t56611_ok : checkTreeNode 11 72 9 [2,1,8,5,4,0,0,6,7,0] [] [] t56611 = true := by
  decide +kernel
def t56610 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t56610_ok : checkTreeNode 11 72 9 [2,1,0,5,4,0,0,6,7,0] [8] [] t56610 = true := by
  decide +kernel
def t29141 : CertTree := (.branch false t56645 [(2,t56646),(5,t56647),(6,t56648),(7,t56649)])
theorem t29141_ok : checkTreeNode 11 72 8 [2,1,0,5,4,0,0,0,7,6] [] [] t29141 = true := by
  dsimp only [t29141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56645_ok,t56646_ok,t56647_ok,t56648_ok,t56649_ok]
  decide +kernel
def t29140 : CertTree := (.branch false t56640 [(2,t56641),(5,t56642),(6,t56643),(8,t56644)])
theorem t29140_ok : checkTreeNode 11 72 8 [2,1,0,5,4,0,0,7,0,6] [] [] t29140 = true := by
  dsimp only [t29140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56640_ok,t56641_ok,t56642_ok,t56643_ok,t56644_ok]
  decide +kernel
def t29139 : CertTree := (.branch false t56635 [(2,t56636),(5,t56637),(7,t56638),(8,t56639)])
theorem t29139_ok : checkTreeNode 11 72 8 [2,1,0,5,4,0,7,0,0,6] [] [] t29139 = true := by
  dsimp only [t29139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56635_ok,t56636_ok,t56637_ok,t56638_ok,t56639_ok]
  decide +kernel
def t29138 : CertTree := (.branch false t56630 [(2,t56631),(6,t56632),(7,t56633),(8,t56634)])
theorem t29138_ok : checkTreeNode 11 72 8 [2,1,0,5,4,7,0,0,0,6] [] [] t29138 = true := by
  dsimp only [t29138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56630_ok,t56631_ok,t56632_ok,t56633_ok,t56634_ok]
  decide +kernel
def t29137 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t29137_ok : checkTreeNode 11 72 8 [2,1,7,5,4,0,0,0,0,6] [] [] t29137 = true := by
  decide +kernel
def t29136 : CertTree := (.dual 30 [(1,p 0x15555548314398834518828c2),(2,p 0x1555544731431882c418820c2),(2,p 0xaaa79e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t29136_ok : checkTreeNode 11 72 8 [2,1,0,5,4,0,0,0,0,6] [7] [] t29136 = true := by
  decide +kernel
def t29135 : CertTree := (.branch false t56625 [(2,t56626),(5,t56627),(6,t56628),(7,t56629)])
theorem t29135_ok : checkTreeNode 11 72 8 [2,1,0,5,4,0,0,0,6,7] [] [] t29135 = true := by
  dsimp only [t29135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56625_ok,t56626_ok,t56627_ok,t56628_ok,t56629_ok]
  decide +kernel
def t29134 : CertTree := (.branch false t56620 [(2,t56621),(5,t56622),(6,t56623),(9,t56624)])
theorem t29134_ok : checkTreeNode 11 72 8 [2,1,0,5,4,0,0,7,6,0] [] [] t29134 = true := by
  dsimp only [t29134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56620_ok,t56621_ok,t56622_ok,t56623_ok,t56624_ok]
  decide +kernel
def t29133 : CertTree := (.dual 9 [(1,p 0x1529492a520e4c831439882c518828c2)] [])
theorem t29133_ok : checkTreeNode 11 72 8 [2,1,0,5,4,0,7,0,6,0] [] [] t29133 = true := by
  decide +kernel
def t29132 : CertTree := (.dual 9997 [(833,p 0x1529492aa92730839439c834618830c2),(1667,p 0x294a2239ce),(833,p 0xa5284210)] [])
theorem t29132_ok : checkTreeNode 11 72 8 [2,1,0,5,4,7,0,0,6,0] [] [] t29132 = true := by
  decide +kernel
def t29131 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873103186),(2,p 0x2a52925554473143188),(2,p 0x1529492a79e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t29131_ok : checkTreeNode 11 72 8 [2,1,7,5,4,0,0,0,6,0] [] [] t29131 = true := by
  decide +kernel
def t29130 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t29130_ok : checkTreeNode 11 72 8 [2,1,0,5,4,0,0,0,6,0] [7] [] t29130 = true := by
  decide +kernel
def t29129 : CertTree := (.branch false t56615 [(2,t56616),(5,t56617),(6,t56618),(8,t56619)])
theorem t29129_ok : checkTreeNode 11 72 8 [2,1,0,5,4,0,0,6,0,7] [] [] t29129 = true := by
  dsimp only [t29129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56615_ok,t56616_ok,t56617_ok,t56618_ok,t56619_ok]
  decide +kernel
def t29128 : CertTree := (.branch false t56610 [(2,t56611),(5,t56612),(6,t56613),(9,t56614)])
theorem t29128_ok : checkTreeNode 11 72 8 [2,1,0,5,4,0,0,6,7,0] [] [] t29128 = true := by
  dsimp only [t29128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56610_ok,t56611_ok,t56612_ok,t56613_ok,t56614_ok]
  decide +kernel
def t29127 : CertTree := (.dual 16 [(1,p 0x1554a4a0524e4c831441882c518828c2),(1,p 0x1554a4a0524e44731431882c418820c2),(3,p 0x2a4a52)] [])
theorem t29127_ok : checkTreeNode 11 72 8 [2,1,0,5,4,0,7,6,0,0] [] [] t29127 = true := by
  decide +kernel
def t29126 : CertTree := (.dual 10000 [(455,p 0x1554a4a0a94730839441c834618830c2),(454,p 0x1554a4a0a92730839439c834518828c2),(1591,p 0xaa64a50)] [])
theorem t29126_ok : checkTreeNode 11 72 8 [2,1,0,5,4,7,0,6,0,0] [] [] t29126 = true := by
  decide +kernel
def t29125 : CertTree := (.dual 30 [(1,p 0x55529282aa9062873103186),(2,p 0x2aa9494154473143188),(2,p 0x1554a4a079e318a),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t29125_ok : checkTreeNode 11 72 8 [2,1,7,5,4,0,0,6,0,0] [] [] t29125 = true := by
  decide +kernel
def t29124 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398834518828c2),(2,p 0x2aa94941544731431882c418820c2),(2,p 0x1554a4a079e318a1c318818c2),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t29124_ok : checkTreeNode 11 72 8 [2,1,0,5,4,0,0,6,0,0] [7] [] t29124 = true := by
  decide +kernel
def t12136 : CertTree := (.branch false t29136 [(2,t29137),(5,t29138),(6,t29139),(7,t29140),(8,t29141)])
theorem t12136_ok : checkTreeNode 11 72 7 [2,1,0,5,4,0,0,0,0,6] [] [] t12136 = true := by
  dsimp only [t12136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29136_ok,t29137_ok,t29138_ok,t29139_ok,t29140_ok,t29141_ok]
  decide +kernel
def t12135 : CertTree := (.branch false t29130 [(2,t29131),(5,t29132),(6,t29133),(7,t29134),(9,t29135)])
theorem t12135_ok : checkTreeNode 11 72 7 [2,1,0,5,4,0,0,0,6,0] [] [] t12135 = true := by
  dsimp only [t12135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29130_ok,t29131_ok,t29132_ok,t29133_ok,t29134_ok,t29135_ok]
  decide +kernel
def t12134 : CertTree := (.branch false t29124 [(2,t29125),(5,t29126),(6,t29127),(8,t29128),(9,t29129)])
theorem t12134_ok : checkTreeNode 11 72 7 [2,1,0,5,4,0,0,6,0,0] [] [] t12134 = true := by
  dsimp only [t12134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29124_ok,t29125_ok,t29126_ok,t29127_ok,t29128_ok,t29129_ok]
  decide +kernel
def t12133 : CertTree := (.dual 9 [(1,p 0x2aaaa520e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t12133_ok : checkTreeNode 11 72 7 [2,1,0,5,4,0,6,0,0,0] [] [] t12133 = true := by
  decide +kernel
def t12132 : CertTree := (.dual 9997 [(833,p 0x2aaaaa92730839441c834618830c2),(834,p 0x2aaa239ce),(833,p 0xaa64210),(833,p 0x2a4a52)] [])
theorem t12132_ok : checkTreeNode 11 72 7 [2,1,0,5,4,6,0,0,0,0] [] [] t12132 = true := by
  decide +kernel
def t12131 : CertTree := (.conflictDup 0 3 3 5)
theorem t12131_ok : checkTreeNode 11 72 7 [2,1,6,5,4,0,0,0,0,0] [] [] t12131 = true := by
  decide +kernel
def t12130 : CertTree := (.dual 30 [(1,p 0x555555548314398834518828c2),(2,p 0x55555544731431882c418820c2),(2,p 0x2aaaa79e318a1c318818c2),(1,p 0x1529291e318c),(9,p 0x5294)] [])
theorem t12130_ok : checkTreeNode 11 72 7 [2,1,0,5,4,0,0,0,0,0] [6] [] t12130 = true := by
  decide +kernel
def t3812 : CertTree := (.branch false t12130 [(2,t12131),(5,t12132),(6,t12133),(7,t12134),(8,t12135),(9,t12136)])
theorem t3812_ok : checkTreeNode 11 72 6 [2,1,0,5,4,0,0,0,0,0] [] [] t3812 = true := by
  dsimp only [t3812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12130_ok,t12131_ok,t12132_ok,t12133_ok,t12134_ok,t12135_ok,t12136_ok]
  decide +kernel
end Pure11L72
