import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224017 : CertTree := (.conflictDup 0 3 7 10)
theorem t224017_ok : checkTreeNode 11 72 15 [3,1,14,2,8,9,11,5,7,6] [] [] t224017 = true := by
  decide +kernel
def t224016 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t224016_ok : checkTreeNode 11 72 15 [3,1,0,2,8,9,11,5,7,6] [14] [] t224016 = true := by
  decide +kernel
def t215663 : CertTree := (.branch false t224016 [(2,t224017)])
theorem t215663_ok : checkTreeNode 11 72 14 [3,1,0,2,8,9,11,5,7,6] [] [] t215663 = true := by
  dsimp only [t215663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224016_ok,t224017_ok]
  decide +kernel
def t199101 : CertTree := (.conflictDup 5 7 7 9)
theorem t199101_ok : checkTreeNode 11 72 13 [3,1,10,0,2,5,12,8,9,6] [] [] t199101 = true := by
  decide +kernel
def t199100 : CertTree := (.conflictDup 1 4 7 10)
theorem t199100_ok : checkTreeNode 11 72 13 [3,1,10,12,2,5,0,8,9,6] [] [] t199100 = true := by
  decide +kernel
def t199099 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t199099_ok : checkTreeNode 11 72 13 [3,1,10,0,2,5,0,8,9,6] [12] [] t199099 = true := by
  decide +kernel
def t198820 : CertTree := (.advance 8 10 t215663)
theorem t198820_ok : checkTreeNode 11 72 13 [3,1,0,2,8,9,11,5,7,6] [] [] t198820 = true := by
  dsimp only [t198820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215663_ok]
  decide +kernel
def t198819 : CertTree := (.conflictDup 2 4 8 10)
theorem t198819_ok : checkTreeNode 11 72 13 [3,1,12,2,9,7,10,5,8,6] [] [] t198819 = true := by
  decide +kernel
def t198818 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t198818_ok : checkTreeNode 11 72 13 [3,1,0,2,9,7,10,5,8,6] [12] [] t198818 = true := by
  decide +kernel
def t198817 : CertTree := (.conflictDup 2 4 8 10)
theorem t198817_ok : checkTreeNode 11 72 13 [3,1,12,2,7,11,10,5,8,6] [] [] t198817 = true := by
  decide +kernel
def t198816 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t198816_ok : checkTreeNode 11 72 13 [3,1,0,2,7,11,10,5,8,6] [12] [] t198816 = true := by
  decide +kernel
def t198815 : CertTree := (.conflictDup 4 6 6 9)
theorem t198815_ok : checkTreeNode 11 72 13 [3,1,0,2,8,12,9,5,6,7] [] [] t198815 = true := by
  decide +kernel
def t198814 : CertTree := (.conflictDup 1 3 8 10)
theorem t198814_ok : checkTreeNode 11 72 13 [3,1,12,2,8,0,9,5,6,7] [] [] t198814 = true := by
  decide +kernel
def t198813 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198813_ok : checkTreeNode 11 72 13 [3,1,0,2,8,0,9,5,6,7] [12] [] t198813 = true := by
  decide +kernel
def t198812 : CertTree := (.conflictDup 4 6 6 8)
theorem t198812_ok : checkTreeNode 11 72 13 [3,1,0,2,8,9,12,5,6,7] [] [] t198812 = true := by
  decide +kernel
def t198811 : CertTree := (.conflictDup 1 3 8 10)
theorem t198811_ok : checkTreeNode 11 72 13 [3,1,12,2,8,9,0,5,6,7] [] [] t198811 = true := by
  decide +kernel
def t198810 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t198810_ok : checkTreeNode 11 72 13 [3,1,0,2,8,9,0,5,6,7] [12] [] t198810 = true := by
  decide +kernel
def t171789 : CertTree := (.branch false t199099 [(3,t199100),(6,t199101)])
theorem t171789_ok : checkTreeNode 11 72 12 [3,1,10,0,2,5,0,8,9,6] [] [] t171789 = true := by
  dsimp only [t171789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199099_ok,t199100_ok,t199101_ok]
  decide +kernel
def t171332 : CertTree := (.conflictDup 3 6 6 9)
theorem t171332_ok : checkTreeNode 11 72 12 [3,1,0,2,8,11,9,5,7,6] [] [] t171332 = true := by
  decide +kernel
def t171331 : CertTree := (.conflictDup 2 4 8 10)
theorem t171331_ok : checkTreeNode 11 72 12 [3,1,11,2,8,0,9,5,7,6] [] [] t171331 = true := by
  decide +kernel
def t171330 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171330_ok : checkTreeNode 11 72 12 [3,1,0,2,8,0,9,5,7,6] [11] [] t171330 = true := by
  decide +kernel
def t171329 : CertTree := (.advance 7 9 t198820)
theorem t171329_ok : checkTreeNode 11 72 12 [3,1,0,2,8,9,11,5,7,6] [] [] t171329 = true := by
  dsimp only [t171329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198820_ok]
  decide +kernel
def t171328 : CertTree := (.conflictDup 2 4 8 10)
theorem t171328_ok : checkTreeNode 11 72 12 [3,1,11,2,8,9,0,5,7,6] [] [] t171328 = true := by
  decide +kernel
def t171327 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t171327_ok : checkTreeNode 11 72 12 [3,1,0,2,8,9,0,5,7,6] [11] [] t171327 = true := by
  decide +kernel
def t171326 : CertTree := (.conflictDup 3 6 6 9)
theorem t171326_ok : checkTreeNode 11 72 12 [3,1,0,2,8,11,7,5,9,6] [] [] t171326 = true := by
  decide +kernel
def t171325 : CertTree := (.conflictDup 0 3 8 10)
theorem t171325_ok : checkTreeNode 11 72 12 [3,1,11,2,8,0,7,5,9,6] [] [] t171325 = true := by
  decide +kernel
def t171324 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171324_ok : checkTreeNode 11 72 12 [3,1,0,2,8,0,7,5,9,6] [11] [] t171324 = true := by
  decide +kernel
def t171323 : CertTree := (.branch false t198818 [(2,t198819)])
theorem t171323_ok : checkTreeNode 11 72 12 [3,1,0,2,9,7,10,5,8,6] [] [] t171323 = true := by
  dsimp only [t171323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198818_ok,t198819_ok]
  decide +kernel
def t171322 : CertTree := (.branch false t198816 [(2,t198817)])
theorem t171322_ok : checkTreeNode 11 72 12 [3,1,0,2,7,11,10,5,8,6] [] [] t171322 = true := by
  dsimp only [t171322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198816_ok,t198817_ok]
  decide +kernel
def t171321 : CertTree := (.conflictDup 1 4 8 10)
theorem t171321_ok : checkTreeNode 11 72 12 [3,1,11,2,7,0,10,5,8,6] [] [] t171321 = true := by
  decide +kernel
def t171320 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t171320_ok : checkTreeNode 11 72 12 [3,1,0,2,7,0,10,5,8,6] [11] [] t171320 = true := by
  decide +kernel
def t171319 : CertTree := (.branch false t198813 [(2,t198814),(5,t198815)])
theorem t171319_ok : checkTreeNode 11 72 12 [3,1,0,2,8,0,9,5,6,7] [] [] t171319 = true := by
  dsimp only [t171319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198813_ok,t198814_ok,t198815_ok]
  decide +kernel
def t171318 : CertTree := (.branch false t198810 [(2,t198811),(6,t198812)])
theorem t171318_ok : checkTreeNode 11 72 12 [3,1,0,2,8,9,0,5,6,7] [] [] t171318 = true := by
  dsimp only [t171318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198810_ok,t198811_ok,t198812_ok]
  decide +kernel
def t136366 : CertTree := (.conflictDup 4 7 7 9)
theorem t136366_ok : checkTreeNode 11 72 11 [3,1,0,0,2,5,10,9,8,6] [] [] t136366 = true := by
  decide +kernel
def t136365 : CertTree := (.conflictDup 3 6 7 9)
theorem t136365_ok : checkTreeNode 11 72 11 [3,1,0,10,2,5,0,9,8,6] [] [] t136365 = true := by
  decide +kernel
def t136364 : CertTree := (.conflictDup 0 3 8 10)
theorem t136364_ok : checkTreeNode 11 72 11 [3,1,10,0,2,5,0,9,8,6] [] [] t136364 = true := by
  decide +kernel
def t136363 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t136363_ok : checkTreeNode 11 72 11 [3,1,0,0,2,5,0,9,8,6] [10] [] t136363 = true := by
  decide +kernel
def t136362 : CertTree := (.conflictDup 5 7 8 10)
theorem t136362_ok : checkTreeNode 11 72 11 [3,1,0,0,2,5,10,8,9,6] [] [] t136362 = true := by
  decide +kernel
def t136361 : CertTree := (.conflictDup 3 6 7 9)
theorem t136361_ok : checkTreeNode 11 72 11 [3,1,0,10,2,5,0,8,9,6] [] [] t136361 = true := by
  decide +kernel
def t136360 : CertTree := (.advance 1 3 t171789)
theorem t136360_ok : checkTreeNode 11 72 11 [3,1,10,0,2,5,0,8,9,6] [] [] t136360 = true := by
  dsimp only [t136360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171789_ok]
  decide +kernel
def t136359 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t136359_ok : checkTreeNode 11 72 11 [3,1,0,0,2,5,0,8,9,6] [10] [] t136359 = true := by
  decide +kernel
def t135744 : CertTree := (.conflictDup 4 6 7 10)
theorem t135744_ok : checkTreeNode 11 72 11 [3,1,0,2,10,8,9,5,7,6] [] [] t135744 = true := by
  decide +kernel
def t135743 : CertTree := (.conflictDup 1 4 8 10)
theorem t135743_ok : checkTreeNode 11 72 11 [3,1,10,2,0,8,9,5,7,6] [] [] t135743 = true := by
  decide +kernel
def t135742 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135742_ok : checkTreeNode 11 72 11 [3,1,0,2,0,8,9,5,7,6] [10] [] t135742 = true := by
  decide +kernel
def t135741 : CertTree := (.conflictDup 5 7 7 10)
theorem t135741_ok : checkTreeNode 11 72 11 [3,1,0,2,9,8,10,5,7,6] [] [] t135741 = true := by
  decide +kernel
def t135740 : CertTree := (.conflictDup 1 4 8 10)
theorem t135740_ok : checkTreeNode 11 72 11 [3,1,10,2,9,8,0,5,7,6] [] [] t135740 = true := by
  decide +kernel
def t135739 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t135739_ok : checkTreeNode 11 72 11 [3,1,0,2,9,8,0,5,7,6] [10] [] t135739 = true := by
  decide +kernel
def t135738 : CertTree := (.branch false t171330 [(2,t171331),(5,t171332)])
theorem t135738_ok : checkTreeNode 11 72 11 [3,1,0,2,8,0,9,5,7,6] [] [] t135738 = true := by
  dsimp only [t135738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171330_ok,t171331_ok,t171332_ok]
  decide +kernel
def t135737 : CertTree := (.branch false t171327 [(2,t171328),(6,t171329)])
theorem t135737_ok : checkTreeNode 11 72 11 [3,1,0,2,8,9,0,5,7,6] [] [] t135737 = true := by
  dsimp only [t135737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171327_ok,t171328_ok,t171329_ok]
  decide +kernel
def t135736 : CertTree := (.conflictDup 4 6 7 10)
theorem t135736_ok : checkTreeNode 11 72 11 [3,1,0,2,10,9,7,5,8,6] [] [] t135736 = true := by
  decide +kernel
def t135735 : CertTree := (.conflictDup 0 3 8 10)
theorem t135735_ok : checkTreeNode 11 72 11 [3,1,10,2,0,9,7,5,8,6] [] [] t135735 = true := by
  decide +kernel
def t135734 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135734_ok : checkTreeNode 11 72 11 [3,1,0,2,0,9,7,5,8,6] [10] [] t135734 = true := by
  decide +kernel
def t135733 : CertTree := (.conflictDup 4 6 7 10)
theorem t135733_ok : checkTreeNode 11 72 11 [3,1,0,2,9,10,7,5,8,6] [] [] t135733 = true := by
  decide +kernel
def t135732 : CertTree := (.conflictDup 0 3 8 10)
theorem t135732_ok : checkTreeNode 11 72 11 [3,1,10,2,9,0,7,5,8,6] [] [] t135732 = true := by
  decide +kernel
def t135731 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t135731_ok : checkTreeNode 11 72 11 [3,1,0,2,9,0,7,5,8,6] [10] [] t135731 = true := by
  decide +kernel
def t135730 : CertTree := (.branch false t171324 [(2,t171325),(5,t171326)])
theorem t135730_ok : checkTreeNode 11 72 11 [3,1,0,2,8,0,7,5,9,6] [] [] t135730 = true := by
  dsimp only [t135730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171324_ok,t171325_ok,t171326_ok]
  decide +kernel
def t135729 : CertTree := (.advance 3 5 t171323)
theorem t135729_ok : checkTreeNode 11 72 11 [3,1,0,2,9,7,10,5,8,6] [] [] t135729 = true := by
  dsimp only [t135729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171323_ok]
  decide +kernel
def t135728 : CertTree := (.conflictDup 0 3 8 10)
theorem t135728_ok : checkTreeNode 11 72 11 [3,1,10,2,9,7,0,5,8,6] [] [] t135728 = true := by
  decide +kernel
def t135727 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t135727_ok : checkTreeNode 11 72 11 [3,1,0,2,9,7,0,5,8,6] [10] [] t135727 = true := by
  decide +kernel
def t135726 : CertTree := (.branch false t171320 [(2,t171321),(5,t171322)])
theorem t135726_ok : checkTreeNode 11 72 11 [3,1,0,2,7,0,10,5,8,6] [] [] t135726 = true := by
  dsimp only [t135726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171320_ok,t171321_ok,t171322_ok]
  decide +kernel
def t135725 : CertTree := (.conflictDup 3 6 7 10)
theorem t135725_ok : checkTreeNode 11 72 11 [3,1,0,2,7,10,0,5,8,6] [] [] t135725 = true := by
  decide +kernel
def t135724 : CertTree := (.conflictDup 0 3 8 10)
theorem t135724_ok : checkTreeNode 11 72 11 [3,1,10,2,7,0,0,5,8,6] [] [] t135724 = true := by
  decide +kernel
def t135723 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t135723_ok : checkTreeNode 11 72 11 [3,1,0,2,7,0,0,5,8,6] [10] [] t135723 = true := by
  decide +kernel
def t135722 : CertTree := (.conflictDup 4 6 7 10)
theorem t135722_ok : checkTreeNode 11 72 11 [3,1,0,2,10,8,9,5,6,7] [] [] t135722 = true := by
  decide +kernel
def t135721 : CertTree := (.conflictDup 1 4 8 10)
theorem t135721_ok : checkTreeNode 11 72 11 [3,1,10,2,0,8,9,5,6,7] [] [] t135721 = true := by
  decide +kernel
def t135720 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135720_ok : checkTreeNode 11 72 11 [3,1,0,2,0,8,9,5,6,7] [10] [] t135720 = true := by
  decide +kernel
def t135719 : CertTree := (.advance 7 9 t171319)
theorem t135719_ok : checkTreeNode 11 72 11 [3,1,0,2,8,0,9,5,6,7] [] [] t135719 = true := by
  dsimp only [t135719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171319_ok]
  decide +kernel
def t135718 : CertTree := (.advance 7 9 t171318)
theorem t135718_ok : checkTreeNode 11 72 11 [3,1,0,2,8,9,0,5,6,7] [] [] t135718 = true := by
  dsimp only [t135718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171318_ok]
  decide +kernel
def t135717 : CertTree := (.dual 9 [(1,p 0x4c731439882c518828c2),(1,p 0x318c)] [])
theorem t135717_ok : checkTreeNode 11 72 11 [3,1,0,2,7,0,10,5,6,8] [] [] t135717 = true := by
  decide +kernel
def t135716 : CertTree := (.conflictDup 3 6 7 10)
theorem t135716_ok : checkTreeNode 11 72 11 [3,1,0,2,7,10,0,5,6,8] [] [] t135716 = true := by
  decide +kernel
def t135715 : CertTree := (.conflictDup 0 3 8 10)
theorem t135715_ok : checkTreeNode 11 72 11 [3,1,10,2,7,0,0,5,6,8] [] [] t135715 = true := by
  decide +kernel
def t135714 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t135714_ok : checkTreeNode 11 72 11 [3,1,0,2,7,0,0,5,6,8] [10] [] t135714 = true := by
  decide +kernel
def t97512 : CertTree := (.branch false t136363 [(2,t136364),(3,t136365),(6,t136366)])
theorem t97512_ok : checkTreeNode 11 72 10 [3,1,0,0,2,5,0,9,8,6] [] [] t97512 = true := by
  dsimp only [t97512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136363_ok,t136364_ok,t136365_ok,t136366_ok]
  decide +kernel
def t97511 : CertTree := (.conflictDup 5 7 8 10)
theorem t97511_ok : checkTreeNode 11 72 10 [3,1,0,0,2,5,9,0,8,6] [] [] t97511 = true := by
  decide +kernel
def t97510 : CertTree := (.dual 9999 [(667,p 0x2aa94730939441c834618830c2),(166,p 0x2a990730839439c834618830c2)] [])
theorem t97510_ok : checkTreeNode 11 72 10 [3,1,0,9,2,5,0,0,8,6] [] [] t97510 = true := by
  decide +kernel
def t97509 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t97509_ok : checkTreeNode 11 72 10 [3,1,9,0,2,5,0,0,8,6] [] [] t97509 = true := by
  decide +kernel
def t97508 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t97508_ok : checkTreeNode 11 72 10 [3,1,0,0,2,5,0,0,8,6] [9] [] t97508 = true := by
  decide +kernel
def t97507 : CertTree := (.branch false t136359 [(2,t136360),(3,t136361),(6,t136362)])
theorem t97507_ok : checkTreeNode 11 72 10 [3,1,0,0,2,5,0,8,9,6] [] [] t97507 = true := by
  dsimp only [t97507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136359_ok,t136360_ok,t136361_ok,t136362_ok]
  decide +kernel
def t97506 : CertTree := (.dual 10006 [(556,p 0x54a4a0524e292614929134618830c2),(1111,p 0xa92940b1c318818c2)] [])
theorem t97506_ok : checkTreeNode 11 72 10 [3,1,0,0,2,5,9,8,0,6] [] [] t97506 = true := by
  decide +kernel
def t97505 : CertTree := (.dual 9999 [(667,p 0x54a4a0a94730939441c834618830c2),(166,p 0x54a4a0990730839439c834618830c2)] [])
theorem t97505_ok : checkTreeNode 11 72 10 [3,1,0,9,2,5,0,8,0,6] [] [] t97505 = true := by
  decide +kernel
def t97504 : CertTree := (.dual 9998 [(769,p 0x54a4a0990730839478c41862083102),(3846,p 0x94a439ce)] [])
theorem t97504_ok : checkTreeNode 11 72 10 [3,1,9,0,2,5,0,8,0,6] [] [] t97504 = true := by
  decide +kernel
def t97503 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t97503_ok : checkTreeNode 11 72 10 [3,1,0,0,2,5,0,8,0,6] [9] [] t97503 = true := by
  decide +kernel
def t96852 : CertTree := (.branch false t135742 [(2,t135743),(4,t135744)])
theorem t96852_ok : checkTreeNode 11 72 10 [3,1,0,2,0,8,9,5,7,6] [] [] t96852 = true := by
  dsimp only [t96852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135742_ok,t135743_ok,t135744_ok]
  decide +kernel
def t96851 : CertTree := (.branch false t135739 [(2,t135740),(6,t135741)])
theorem t96851_ok : checkTreeNode 11 72 10 [3,1,0,2,9,8,0,5,7,6] [] [] t96851 = true := by
  dsimp only [t96851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135739_ok,t135740_ok,t135741_ok]
  decide +kernel
def t96850 : CertTree := (.conflictDup 0 3 8 10)
theorem t96850_ok : checkTreeNode 11 72 10 [3,1,9,2,0,8,0,5,7,6] [] [] t96850 = true := by
  decide +kernel
def t96849 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t96849_ok : checkTreeNode 11 72 10 [3,1,0,2,0,8,0,5,7,6] [9] [] t96849 = true := by
  decide +kernel
def t96848 : CertTree := (.advance 3 5 t135738)
theorem t96848_ok : checkTreeNode 11 72 10 [3,1,0,2,8,0,9,5,7,6] [] [] t96848 = true := by
  dsimp only [t96848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135738_ok]
  decide +kernel
def t96847 : CertTree := (.advance 3 5 t135737)
theorem t96847_ok : checkTreeNode 11 72 10 [3,1,0,2,8,9,0,5,7,6] [] [] t96847 = true := by
  dsimp only [t96847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135737_ok]
  decide +kernel
def t96846 : CertTree := (.conflictDup 0 3 8 10)
theorem t96846_ok : checkTreeNode 11 72 10 [3,1,9,2,8,0,0,5,7,6] [] [] t96846 = true := by
  decide +kernel
def t96845 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t96845_ok : checkTreeNode 11 72 10 [3,1,0,2,8,0,0,5,7,6] [9] [] t96845 = true := by
  decide +kernel
def t96844 : CertTree := (.branch false t135734 [(2,t135735),(4,t135736)])
theorem t96844_ok : checkTreeNode 11 72 10 [3,1,0,2,0,9,7,5,8,6] [] [] t96844 = true := by
  dsimp only [t96844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135734_ok,t135735_ok,t135736_ok]
  decide +kernel
def t96843 : CertTree := (.branch false t135731 [(2,t135732),(5,t135733)])
theorem t96843_ok : checkTreeNode 11 72 10 [3,1,0,2,9,0,7,5,8,6] [] [] t96843 = true := by
  dsimp only [t96843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135731_ok,t135732_ok,t135733_ok]
  decide +kernel
def t96842 : CertTree := (.conflictDup 0 3 7 9)
theorem t96842_ok : checkTreeNode 11 72 10 [3,1,9,2,0,0,7,5,8,6] [] [] t96842 = true := by
  decide +kernel
def t96841 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t96841_ok : checkTreeNode 11 72 10 [3,1,0,2,0,0,7,5,8,6] [9] [] t96841 = true := by
  decide +kernel
def t96840 : CertTree := (.conflictDup 5 7 8 10)
theorem t96840_ok : checkTreeNode 11 72 10 [3,1,0,2,0,8,7,5,9,6] [] [] t96840 = true := by
  decide +kernel
def t96839 : CertTree := (.dual 10003 [(714,p 0xa94940a49c4a4c2c518820c2),(715,p 0xa94940a49c4a4c24418820c2)] [])
theorem t96839_ok : checkTreeNode 11 72 10 [3,1,0,2,9,8,7,5,0,6] [] [] t96839 = true := by
  decide +kernel
def t96838 : CertTree := (.conflictDup 1 4 6 8)
theorem t96838_ok : checkTreeNode 11 72 10 [3,1,9,2,0,8,7,5,0,6] [] [] t96838 = true := by
  decide +kernel
def t96837 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t96837_ok : checkTreeNode 11 72 10 [3,1,0,2,0,8,7,5,0,6] [9] [] t96837 = true := by
  decide +kernel
def t96836 : CertTree := (.advance 3 5 t135730)
theorem t96836_ok : checkTreeNode 11 72 10 [3,1,0,2,8,0,7,5,9,6] [] [] t96836 = true := by
  dsimp only [t96836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135730_ok]
  decide +kernel
def t96835 : CertTree := (.dual 10003 [(714,p 0xa94940a49c4a4c2c518820c2),(715,p 0xa94940a49c4a4c24418820c2)] [])
theorem t96835_ok : checkTreeNode 11 72 10 [3,1,0,2,8,9,7,5,0,6] [] [] t96835 = true := by
  decide +kernel
def t96834 : CertTree := (.conflictDup 1 4 6 8)
theorem t96834_ok : checkTreeNode 11 72 10 [3,1,9,2,8,0,7,5,0,6] [] [] t96834 = true := by
  decide +kernel
def t96833 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t96833_ok : checkTreeNode 11 72 10 [3,1,0,2,8,0,7,5,0,6] [9] [] t96833 = true := by
  decide +kernel
def t96832 : CertTree := (.conflictDup 6 8 8 10)
theorem t96832_ok : checkTreeNode 11 72 10 [3,1,0,2,0,7,9,5,8,6] [] [] t96832 = true := by
  decide +kernel
def t96831 : CertTree := (.branch false t135727 [(2,t135728),(6,t135729)])
theorem t96831_ok : checkTreeNode 11 72 10 [3,1,0,2,9,7,0,5,8,6] [] [] t96831 = true := by
  dsimp only [t96831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135727_ok,t135728_ok,t135729_ok]
  decide +kernel
def t96830 : CertTree := (.conflictDup 0 3 7 9)
theorem t96830_ok : checkTreeNode 11 72 10 [3,1,9,2,0,7,0,5,8,6] [] [] t96830 = true := by
  decide +kernel
def t96829 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t96829_ok : checkTreeNode 11 72 10 [3,1,0,2,0,7,0,5,8,6] [9] [] t96829 = true := by
  decide +kernel
def t96828 : CertTree := (.conflictDup 5 7 8 10)
theorem t96828_ok : checkTreeNode 11 72 10 [3,1,0,2,0,7,8,5,9,6] [] [] t96828 = true := by
  decide +kernel
def t96827 : CertTree := (.dual 10003 [(714,p 0xa94940a49c4a4c2c518820c2),(715,p 0xa94940a49c4a4c24418820c2)] [])
theorem t96827_ok : checkTreeNode 11 72 10 [3,1,0,2,9,7,8,5,0,6] [] [] t96827 = true := by
  decide +kernel
def t96826 : CertTree := (.conflictDup 0 3 6 8)
theorem t96826_ok : checkTreeNode 11 72 10 [3,1,9,2,0,7,8,5,0,6] [] [] t96826 = true := by
  decide +kernel
def t96825 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t96825_ok : checkTreeNode 11 72 10 [3,1,0,2,0,7,8,5,0,6] [9] [] t96825 = true := by
  decide +kernel
def t96824 : CertTree := (.conflictDup 4 6 8 10)
theorem t96824_ok : checkTreeNode 11 72 10 [3,1,0,2,8,7,0,5,9,6] [] [] t96824 = true := by
  decide +kernel
def t96823 : CertTree := (.dual 10 [(1,p 0xa94940a49c524c34518828c2)] [])
theorem t96823_ok : checkTreeNode 11 72 10 [3,1,0,2,8,7,9,5,0,6] [] [] t96823 = true := by
  decide +kernel
def t96822 : CertTree := (.conflictDup 0 4 4 6)
theorem t96822_ok : checkTreeNode 11 72 10 [3,1,9,2,8,7,0,5,0,6] [] [] t96822 = true := by
  decide +kernel
def t96821 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t96821_ok : checkTreeNode 11 72 10 [3,1,0,2,8,7,0,5,0,6] [9] [] t96821 = true := by
  decide +kernel
def t96820 : CertTree := (.branch false t135723 [(2,t135724),(5,t135725),(6,t135726)])
theorem t96820_ok : checkTreeNode 11 72 10 [3,1,0,2,7,0,0,5,8,6] [] [] t96820 = true := by
  dsimp only [t96820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135723_ok,t135724_ok,t135725_ok,t135726_ok]
  decide +kernel
def t96819 : CertTree := (.branch false t135720 [(2,t135721),(4,t135722)])
theorem t96819_ok : checkTreeNode 11 72 10 [3,1,0,2,0,8,9,5,6,7] [] [] t96819 = true := by
  dsimp only [t96819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135720_ok,t135721_ok,t135722_ok]
  decide +kernel
def t96818 : CertTree := (.conflictDup 3 5 7 9)
theorem t96818_ok : checkTreeNode 11 72 10 [3,1,0,2,9,8,0,5,6,7] [] [] t96818 = true := by
  decide +kernel
def t96817 : CertTree := (.conflictDup 0 3 8 10)
theorem t96817_ok : checkTreeNode 11 72 10 [3,1,9,2,0,8,0,5,6,7] [] [] t96817 = true := by
  decide +kernel
def t96816 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t96816_ok : checkTreeNode 11 72 10 [3,1,0,2,0,8,0,5,6,7] [9] [] t96816 = true := by
  decide +kernel
def t96815 : CertTree := (.advance 3 5 t135719)
theorem t96815_ok : checkTreeNode 11 72 10 [3,1,0,2,8,0,9,5,6,7] [] [] t96815 = true := by
  dsimp only [t96815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135719_ok]
  decide +kernel
def t96814 : CertTree := (.advance 3 5 t135718)
theorem t96814_ok : checkTreeNode 11 72 10 [3,1,0,2,8,9,0,5,6,7] [] [] t96814 = true := by
  dsimp only [t96814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135718_ok]
  decide +kernel
def t96813 : CertTree := (.conflictDup 0 3 8 10)
theorem t96813_ok : checkTreeNode 11 72 10 [3,1,9,2,8,0,0,5,6,7] [] [] t96813 = true := by
  decide +kernel
def t96812 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t96812_ok : checkTreeNode 11 72 10 [3,1,0,2,8,0,0,5,6,7] [9] [] t96812 = true := by
  decide +kernel
def t96811 : CertTree := (.conflictDup 6 8 8 10)
theorem t96811_ok : checkTreeNode 11 72 10 [3,1,0,2,0,7,9,5,6,8] [] [] t96811 = true := by
  decide +kernel
def t96810 : CertTree := (.conflictDup 3 5 7 9)
theorem t96810_ok : checkTreeNode 11 72 10 [3,1,0,2,9,7,0,5,6,8] [] [] t96810 = true := by
  decide +kernel
def t96809 : CertTree := (.conflictDup 2 4 7 9)
theorem t96809_ok : checkTreeNode 11 72 10 [3,1,9,2,0,7,0,5,6,8] [] [] t96809 = true := by
  decide +kernel
def t96808 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t96808_ok : checkTreeNode 11 72 10 [3,1,0,2,0,7,0,5,6,8] [9] [] t96808 = true := by
  decide +kernel
def t96807 : CertTree := (.branch false t135714 [(2,t135715),(5,t135716),(6,t135717)])
theorem t96807_ok : checkTreeNode 11 72 10 [3,1,0,2,7,0,0,5,6,8] [] [] t96807 = true := by
  dsimp only [t96807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135714_ok,t135715_ok,t135716_ok,t135717_ok]
  decide +kernel
def t96806 : CertTree := (.conflictDup 5 7 8 10)
theorem t96806_ok : checkTreeNode 11 72 10 [3,1,0,2,0,6,9,5,8,7] [] [] t96806 = true := by
  decide +kernel
def t96805 : CertTree := (.conflictDup 4 6 8 10)
theorem t96805_ok : checkTreeNode 11 72 10 [3,1,0,2,9,6,0,5,8,7] [] [] t96805 = true := by
  decide +kernel
def t96804 : CertTree := (.conflictDup 0 4 8 10)
theorem t96804_ok : checkTreeNode 11 72 10 [3,1,9,2,0,6,0,5,8,7] [] [] t96804 = true := by
  decide +kernel
def t96803 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t96803_ok : checkTreeNode 11 72 10 [3,1,0,2,0,6,0,5,8,7] [9] [] t96803 = true := by
  decide +kernel
def t59732 : CertTree := (.branch false t97508 [(2,t97509),(3,t97510),(6,t97511),(7,t97512)])
theorem t59732_ok : checkTreeNode 11 72 9 [3,1,0,0,2,5,0,0,8,6] [] [] t59732 = true := by
  dsimp only [t59732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97508_ok,t97509_ok,t97510_ok,t97511_ok,t97512_ok]
  decide +kernel
def t59731 : CertTree := (.branch false t97503 [(2,t97504),(3,t97505),(6,t97506),(8,t97507)])
theorem t59731_ok : checkTreeNode 11 72 9 [3,1,0,0,2,5,0,8,0,6] [] [] t59731 = true := by
  dsimp only [t59731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97503_ok,t97504_ok,t97505_ok,t97506_ok,t97507_ok]
  decide +kernel
def t59730 : CertTree := (.dual 20 [(1,p 0xaaa520e29061482913c718830c2),(2,p 0x2a990838b1c318818c2)] [])
theorem t59730_ok : checkTreeNode 11 72 9 [3,1,0,0,2,5,8,0,0,6] [] [] t59730 = true := by
  decide +kernel
def t59729 : CertTree := (.dual 12 [(1,p 0xaaaa92730939441c834618830c2)] [])
theorem t59729_ok : checkTreeNode 11 72 9 [3,1,0,8,2,5,0,0,0,6] [] [] t59729 = true := by
  decide +kernel
def t59728 : CertTree := (.dual 10003 [(667,p 0xaaa890730839478c41862083102),(666,p 0x1344739c2908),(4667,p 0x9a239ce),(667,p 0x264210)] [])
theorem t59728_ok : checkTreeNode 11 72 9 [3,1,8,0,2,5,0,0,0,6] [] [] t59728 = true := by
  decide +kernel
def t59727 : CertTree := (.dual 30 [(1,p 0x1555528e610728f34518828c2),(2,p 0x1555520e60e728d2c418820c2),(2,p 0xaaa78e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t59727_ok : checkTreeNode 11 72 9 [3,1,0,0,2,5,0,0,0,6] [8] [] t59727 = true := by
  decide +kernel
def t59242 : CertTree := (.conflictDup 6 8 8 10)
theorem t59242_ok : checkTreeNode 11 72 9 [3,1,0,2,0,0,8,5,7,6] [] [] t59242 = true := by
  decide +kernel
def t59241 : CertTree := (.branch false t96849 [(2,t96850),(4,t96851),(6,t96852)])
theorem t59241_ok : checkTreeNode 11 72 9 [3,1,0,2,0,8,0,5,7,6] [] [] t59241 = true := by
  dsimp only [t59241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96849_ok,t96850_ok,t96851_ok,t96852_ok]
  decide +kernel
def t59240 : CertTree := (.branch false t96845 [(2,t96846),(5,t96847),(6,t96848)])
theorem t59240_ok : checkTreeNode 11 72 9 [3,1,0,2,8,0,0,5,7,6] [] [] t59240 = true := by
  dsimp only [t59240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96845_ok,t96846_ok,t96847_ok,t96848_ok]
  decide +kernel
def t59239 : CertTree := (.conflictDup 0 3 7 9)
theorem t59239_ok : checkTreeNode 11 72 9 [3,1,8,2,0,0,0,5,7,6] [] [] t59239 = true := by
  decide +kernel
def t59238 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t59238_ok : checkTreeNode 11 72 9 [3,1,0,2,0,0,0,5,7,6] [8] [] t59238 = true := by
  decide +kernel
def t59237 : CertTree := (.branch false t96841 [(2,t96842),(4,t96843),(5,t96844)])
theorem t59237_ok : checkTreeNode 11 72 9 [3,1,0,2,0,0,7,5,8,6] [] [] t59237 = true := by
  dsimp only [t59237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96841_ok,t96842_ok,t96843_ok,t96844_ok]
  decide +kernel
def t59236 : CertTree := (.branch false t96837 [(2,t96838),(4,t96839),(8,t96840)])
theorem t59236_ok : checkTreeNode 11 72 9 [3,1,0,2,0,8,7,5,0,6] [] [] t59236 = true := by
  dsimp only [t59236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96837_ok,t96838_ok,t96839_ok,t96840_ok]
  decide +kernel
def t59235 : CertTree := (.branch false t96833 [(2,t96834),(5,t96835),(8,t96836)])
theorem t59235_ok : checkTreeNode 11 72 9 [3,1,0,2,8,0,7,5,0,6] [] [] t59235 = true := by
  dsimp only [t59235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96833_ok,t96834_ok,t96835_ok,t96836_ok]
  decide +kernel
def t59234 : CertTree := (.conflictDup 0 3 6 8)
theorem t59234_ok : checkTreeNode 11 72 9 [3,1,8,2,0,0,7,5,0,6] [] [] t59234 = true := by
  decide +kernel
def t59233 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t59233_ok : checkTreeNode 11 72 9 [3,1,0,2,0,0,7,5,0,6] [8] [] t59233 = true := by
  decide +kernel
def t59232 : CertTree := (.branch false t96829 [(2,t96830),(4,t96831),(6,t96832)])
theorem t59232_ok : checkTreeNode 11 72 9 [3,1,0,2,0,7,0,5,8,6] [] [] t59232 = true := by
  dsimp only [t59232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96829_ok,t96830_ok,t96831_ok,t96832_ok]
  decide +kernel
def t59231 : CertTree := (.branch false t96825 [(2,t96826),(4,t96827),(8,t96828)])
theorem t59231_ok : checkTreeNode 11 72 9 [3,1,0,2,0,7,8,5,0,6] [] [] t59231 = true := by
  dsimp only [t59231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96825_ok,t96826_ok,t96827_ok,t96828_ok]
  decide +kernel
def t59230 : CertTree := (.branch false t96821 [(2,t96822),(6,t96823),(8,t96824)])
theorem t59230_ok : checkTreeNode 11 72 9 [3,1,0,2,8,7,0,5,0,6] [] [] t59230 = true := by
  dsimp only [t59230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96821_ok,t96822_ok,t96823_ok,t96824_ok]
  decide +kernel
def t59229 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t59229_ok : checkTreeNode 11 72 9 [3,1,8,2,0,7,0,5,0,6] [] [] t59229 = true := by
  decide +kernel
def t59228 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t59228_ok : checkTreeNode 11 72 9 [3,1,0,2,0,7,0,5,0,6] [8] [] t59228 = true := by
  decide +kernel
def t59227 : CertTree := (.advance 3 5 t96820)
theorem t59227_ok : checkTreeNode 11 72 9 [3,1,0,2,7,0,0,5,8,6] [] [] t59227 = true := by
  dsimp only [t59227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96820_ok]
  decide +kernel
def t59226 : CertTree := (.dual 9 [(1,p 0x54a4a0524e4c831439882c518828c2),(2,p 0x4a52)] [])
theorem t59226_ok : checkTreeNode 11 72 9 [3,1,0,2,7,0,8,5,0,6] [] [] t59226 = true := by
  decide +kernel
def t59225 : CertTree := (.dual 9998 [(833,p 0x54a4a0a92730839441c834618830c2),(834,p 0x94a439ce),(3333,p 0x4a52)] [])
theorem t59225_ok : checkTreeNode 11 72 9 [3,1,0,2,7,8,0,5,0,6] [] [] t59225 = true := by
  decide +kernel
def t59224 : CertTree := (.conflictDup 1 3 3 5)
theorem t59224_ok : checkTreeNode 11 72 9 [3,1,8,2,7,0,0,5,0,6] [] [] t59224 = true := by
  decide +kernel
def t59223 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t59223_ok : checkTreeNode 11 72 9 [3,1,0,2,7,0,0,5,0,6] [8] [] t59223 = true := by
  decide +kernel
def t59222 : CertTree := (.conflictDup 6 8 8 10)
theorem t59222_ok : checkTreeNode 11 72 9 [3,1,0,2,0,0,8,5,6,7] [] [] t59222 = true := by
  decide +kernel
def t59221 : CertTree := (.branch false t96816 [(2,t96817),(4,t96818),(6,t96819)])
theorem t59221_ok : checkTreeNode 11 72 9 [3,1,0,2,0,8,0,5,6,7] [] [] t59221 = true := by
  dsimp only [t59221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96816_ok,t96817_ok,t96818_ok,t96819_ok]
  decide +kernel
def t59220 : CertTree := (.branch false t96812 [(2,t96813),(5,t96814),(6,t96815)])
theorem t59220_ok : checkTreeNode 11 72 9 [3,1,0,2,8,0,0,5,6,7] [] [] t59220 = true := by
  dsimp only [t59220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96812_ok,t96813_ok,t96814_ok,t96815_ok]
  decide +kernel
def t59219 : CertTree := (.conflictDup 1 4 7 9)
theorem t59219_ok : checkTreeNode 11 72 9 [3,1,8,2,0,0,0,5,6,7] [] [] t59219 = true := by
  decide +kernel
def t59218 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t59218_ok : checkTreeNode 11 72 9 [3,1,0,2,0,0,0,5,6,7] [8] [] t59218 = true := by
  decide +kernel
def t59217 : CertTree := (.branch false t96808 [(2,t96809),(4,t96810),(6,t96811)])
theorem t59217_ok : checkTreeNode 11 72 9 [3,1,0,2,0,7,0,5,6,8] [] [] t59217 = true := by
  dsimp only [t59217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96808_ok,t96809_ok,t96810_ok,t96811_ok]
  decide +kernel
def t59216 : CertTree := (.dual 10002 [(833,p 0x54a5245290294722394824418820c2),(834,p 0x2a529229481e314824418820c2)] [])
theorem t59216_ok : checkTreeNode 11 72 9 [3,1,0,2,0,7,8,5,6,0] [] [] t59216 = true := by
  decide +kernel
def t59215 : CertTree := (.dual 9999 [(667,p 0xa94a48a520a94730939441c834618830c2),(166,p 0x54a52452904c939841ca34618830c2)] [])
theorem t59215_ok : checkTreeNode 11 72 9 [3,1,0,2,8,7,0,5,6,0] [] [] t59215 = true := by
  decide +kernel
def t59214 : CertTree := (.conflictDup 1 4 7 9)
theorem t59214_ok : checkTreeNode 11 72 9 [3,1,8,2,0,7,0,5,6,0] [] [] t59214 = true := by
  decide +kernel
def t59213 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t59213_ok : checkTreeNode 11 72 9 [3,1,0,2,0,7,0,5,6,0] [8] [] t59213 = true := by
  decide +kernel
def t59212 : CertTree := (.advance 3 5 t96807)
theorem t59212_ok : checkTreeNode 11 72 9 [3,1,0,2,7,0,0,5,6,8] [] [] t59212 = true := by
  dsimp only [t59212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96807_ok]
  decide +kernel
def t59211 : CertTree := (.dual 16 [(1,p 0xa94a48a520528e4c931439882c518828c2),(1,p 0xa94a48a520528e44731431882c418820c2),(8,p 0x5294)] [])
theorem t59211_ok : checkTreeNode 11 72 9 [3,1,0,2,7,0,8,5,6,0] [] [] t59211 = true := by
  decide +kernel
def t59210 : CertTree := (.dual 9999 [(667,p 0xa94a48a520a94730939441c834618830c2),(166,p 0x54a52452904c939841ca34618830c2)] [])
theorem t59210_ok : checkTreeNode 11 72 9 [3,1,0,2,7,8,0,5,6,0] [] [] t59210 = true := by
  decide +kernel
def t59209 : CertTree := (.conflictDup 1 4 7 9)
theorem t59209_ok : checkTreeNode 11 72 9 [3,1,8,2,7,0,0,5,6,0] [] [] t59209 = true := by
  decide +kernel
def t59208 : CertTree := (.dual 30 [(1,p 0x15294914a415548314398834518828c2),(2,p 0x15294914a41544731431882c418820c2),(2,p 0xa94a48a52079e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t59208_ok : checkTreeNode 11 72 9 [3,1,0,2,7,0,0,5,6,0] [8] [] t59208 = true := by
  decide +kernel
def t59207 : CertTree := (.branch false t96803 [(2,t96804),(4,t96805),(6,t96806)])
theorem t59207_ok : checkTreeNode 11 72 9 [3,1,0,2,0,6,0,5,8,7] [] [] t59207 = true := by
  dsimp only [t59207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96803_ok,t96804_ok,t96805_ok,t96806_ok]
  decide +kernel
def t59206 : CertTree := (.dual 4999 [(128,p 0x54a4a0524e25262239482c518828c2),(513,p 0x54a4a0524e25261e394824418820c2),(128,p 0x2a4a5025271e314824418820c2)] [])
theorem t59206_ok : checkTreeNode 11 72 9 [3,1,0,2,0,6,8,5,0,7] [] [] t59206 = true := by
  decide +kernel
def t59205 : CertTree := (.dual 10000 [(667,p 0x54a4a0a94730939441c834618830c2),(166,p 0x54a4a0990730839439c834618830c2),(3167,p 0x4a52)] [])
theorem t59205_ok : checkTreeNode 11 72 9 [3,1,0,2,8,6,0,5,0,7] [] [] t59205 = true := by
  decide +kernel
def t59204 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t59204_ok : checkTreeNode 11 72 9 [3,1,8,2,0,6,0,5,0,7] [] [] t59204 = true := by
  decide +kernel
def t59203 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t59203_ok : checkTreeNode 11 72 9 [3,1,0,2,0,6,0,5,0,7] [8] [] t59203 = true := by
  decide +kernel
def t30387 : CertTree := (.branch false t59727 [(2,t59728),(3,t59729),(6,t59730),(7,t59731),(8,t59732)])
theorem t30387_ok : checkTreeNode 11 72 8 [3,1,0,0,2,5,0,0,0,6] [] [] t30387 = true := by
  dsimp only [t30387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59727_ok,t59728_ok,t59729_ok,t59730_ok,t59731_ok,t59732_ok]
  decide +kernel
def t30143 : CertTree := (.branch false t59238 [(2,t59239),(4,t59240),(5,t59241),(6,t59242)])
theorem t30143_ok : checkTreeNode 11 72 8 [3,1,0,2,0,0,0,5,7,6] [] [] t30143 = true := by
  dsimp only [t30143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59238_ok,t59239_ok,t59240_ok,t59241_ok,t59242_ok]
  decide +kernel
def t30142 : CertTree := (.branch false t59233 [(2,t59234),(4,t59235),(5,t59236),(8,t59237)])
theorem t30142_ok : checkTreeNode 11 72 8 [3,1,0,2,0,0,7,5,0,6] [] [] t30142 = true := by
  dsimp only [t30142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59233_ok,t59234_ok,t59235_ok,t59236_ok,t59237_ok]
  decide +kernel
def t30141 : CertTree := (.branch false t59228 [(2,t59229),(4,t59230),(6,t59231),(8,t59232)])
theorem t30141_ok : checkTreeNode 11 72 8 [3,1,0,2,0,7,0,5,0,6] [] [] t30141 = true := by
  dsimp only [t30141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59228_ok,t59229_ok,t59230_ok,t59231_ok,t59232_ok]
  decide +kernel
def t30140 : CertTree := (.branch false t59223 [(2,t59224),(5,t59225),(6,t59226),(8,t59227)])
theorem t30140_ok : checkTreeNode 11 72 8 [3,1,0,2,7,0,0,5,0,6] [] [] t30140 = true := by
  dsimp only [t30140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59223_ok,t59224_ok,t59225_ok,t59226_ok,t59227_ok]
  decide +kernel
def t30139 : CertTree := (.dual 30 [(1,p 0xa9494155511ca40c51852882942),(2,p 0x2a52505513c62902946),(2,p 0x1529281e79a2948),(1,p 0xa4a479a294a)] [])
theorem t30139_ok : checkTreeNode 11 72 8 [3,1,7,2,0,0,0,5,0,6] [] [] t30139 = true := by
  decide +kernel
def t30138 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t30138_ok : checkTreeNode 11 72 8 [3,1,0,2,0,0,0,5,0,6] [7] [] t30138 = true := by
  decide +kernel
def t30137 : CertTree := (.branch false t59218 [(2,t59219),(4,t59220),(5,t59221),(6,t59222)])
theorem t30137_ok : checkTreeNode 11 72 8 [3,1,0,2,0,0,0,5,6,7] [] [] t30137 = true := by
  dsimp only [t30137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59218_ok,t59219_ok,t59220_ok,t59221_ok,t59222_ok]
  decide +kernel
def t30136 : CertTree := (.dual 9999 [(667,p 0x15294914a40a51c99e39482c518820c2),(666,p 0x15294914a40a51c89e39482c418820c2),(4667,p 0x5294)] [])
theorem t30136_ok : checkTreeNode 11 72 8 [3,1,0,2,0,0,7,5,6,0] [] [] t30136 = true := by
  decide +kernel
def t30135 : CertTree := (.branch false t59213 [(2,t59214),(4,t59215),(6,t59216),(9,t59217)])
theorem t30135_ok : checkTreeNode 11 72 8 [3,1,0,2,0,7,0,5,6,0] [] [] t30135 = true := by
  dsimp only [t30135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59213_ok,t59214_ok,t59215_ok,t59216_ok,t59217_ok]
  decide +kernel
def t30134 : CertTree := (.branch false t59208 [(2,t59209),(5,t59210),(6,t59211),(9,t59212)])
theorem t30134_ok : checkTreeNode 11 72 8 [3,1,0,2,7,0,0,5,6,0] [] [] t30134 = true := by
  dsimp only [t30134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59208_ok,t59209_ok,t59210_ok,t59211_ok,t59212_ok]
  decide +kernel
def t30133 : CertTree := (.conflictDup 0 3 7 9)
theorem t30133_ok : checkTreeNode 11 72 8 [3,1,7,2,0,0,0,5,6,0] [] [] t30133 = true := by
  decide +kernel
def t30132 : CertTree := (.dual 30 [(1,p 0x2a529229482aaa2394834518828c2),(2,p 0x2a529229482a89e31482c418820c2),(2,p 0x2a529229481e79a29481c318818c2),(1,p 0x54a52479a294a),(9,p 0x5294)] [])
theorem t30132_ok : checkTreeNode 11 72 8 [3,1,0,2,0,0,0,5,6,0] [7] [] t30132 = true := by
  decide +kernel
def t30131 : CertTree := (.branch false t59203 [(2,t59204),(4,t59205),(6,t59206),(8,t59207)])
theorem t30131_ok : checkTreeNode 11 72 8 [3,1,0,2,0,6,0,5,0,7] [] [] t30131 = true := by
  dsimp only [t30131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59203_ok,t59204_ok,t59205_ok,t59206_ok,t59207_ok]
  decide +kernel
def t30130 : CertTree := (.dual 17 [(1,p 0x15294914a41528e622414834618828c2),(1,p 0x15294914a41320e61a314824418820c2)] [])
theorem t30130_ok : checkTreeNode 11 72 8 [3,1,0,2,0,6,0,5,7,0] [] [] t30130 = true := by
  decide +kernel
def t30129 : CertTree := (.dual 10003 [(286,p 0x1554a4a0524e292622394834518828c2),(285,p 0x1554a4a0524e25261e39482c418820c2),(572,p 0x1554a4a0524e25261e394824418820c2),(286,p 0xaaa525029271e314824418820c2)] [])
theorem t30129_ok : checkTreeNode 11 72 8 [3,1,0,2,0,6,7,5,0,0] [] [] t30129 = true := by
  decide +kernel
def t30128 : CertTree := (.dual 10000 [(667,p 0x1554a4a0a94730939441c834618830c2),(166,p 0x1554a4a0990730839439c834618830c2),(3167,p 0x2a4a52)] [])
theorem t30128_ok : checkTreeNode 11 72 8 [3,1,0,2,7,6,0,5,0,0] [] [] t30128 = true := by
  decide +kernel
def t30127 : CertTree := (.dual 30 [(1,p 0x1554a4a0a9473111ca40c51852882942),(2,p 0x55529282a41cc3c62902946),(2,p 0x2aa94940f1ce61a2948),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t30127_ok : checkTreeNode 11 72 8 [3,1,7,2,0,6,0,5,0,0] [] [] t30127 = true := by
  decide +kernel
def t30126 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t30126_ok : checkTreeNode 11 72 8 [3,1,0,2,0,6,0,5,0,0] [7] [] t30126 = true := by
  decide +kernel
def t12581 : CertTree := (.advance 4 6 t30387)
theorem t12581_ok : checkTreeNode 11 72 7 [3,1,0,0,2,5,0,0,0,6] [] [] t12581 = true := by
  dsimp only [t12581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30387_ok]
  decide +kernel
def t12580 : CertTree := (.dual 10003 [(667,p 0x2a529255524e612728f34618830c2),(666,p 0x2a52924d11ce60e728b1c318818c2),(1334,p 0xa5284210),(4666,p 0x5294)] [])
theorem t12580_ok : checkTreeNode 11 72 7 [3,1,0,0,2,5,0,0,6,0] [] [] t12580 = true := by
  decide +kernel
def t12579 : CertTree := (.dual 9999 [(714,p 0x2aa94941528e614729134618830c2),(1429,p 0x5494a418c6),(1428,p 0x2a4a52),(2858,p 0x5294)] [])
theorem t12579_ok : checkTreeNode 11 72 7 [3,1,0,0,2,5,0,6,0,0] [] [] t12579 = true := by
  decide +kernel
def t12578 : CertTree := (.dual 10002 [(244,p 0x2aaaa520e29061482913c718838c2),(488,p 0x2aaaa520e250612828f2c418820c2),(975,p 0xaaa890838b1c318818c2),(1708,p 0x2a4a52)] [])
theorem t12578_ok : checkTreeNode 11 72 7 [3,1,0,0,2,5,6,0,0,0] [] [] t12578 = true := by
  decide +kernel
def t12577 : CertTree := (.dual 9997 [(833,p 0x2aaaaa92730839441c834618830c2),(834,p 0x2aaa239ce),(833,p 0xaa64210),(833,p 0x2a4a52)] [])
theorem t12577_ok : checkTreeNode 11 72 7 [3,1,0,6,2,5,0,0,0,0] [] [] t12577 = true := by
  decide +kernel
def t12576 : CertTree := (.conflictDup 1 3 4 6)
theorem t12576_ok : checkTreeNode 11 72 7 [3,1,6,0,2,5,0,0,0,0] [] [] t12576 = true := by
  decide +kernel
def t12575 : CertTree := (.dual 30 [(1,p 0x55555528e610728f34518828c2),(2,p 0x55555520e60e728d2c418820c2),(2,p 0x2aaaa78e730b1c318818c2),(1,p 0xa94948739c2108),(9,p 0x5294)] [])
theorem t12575_ok : checkTreeNode 11 72 7 [3,1,0,0,2,5,0,0,0,0] [6] [] t12575 = true := by
  decide +kernel
def t12402 : CertTree := (.branch false t30138 [(2,t30139),(4,t30140),(5,t30141),(6,t30142),(8,t30143)])
theorem t12402_ok : checkTreeNode 11 72 7 [3,1,0,2,0,0,0,5,0,6] [] [] t12402 = true := by
  dsimp only [t12402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30138_ok,t30139_ok,t30140_ok,t30141_ok,t30142_ok,t30143_ok]
  decide +kernel
def t12401 : CertTree := (.branch false t30132 [(2,t30133),(4,t30134),(5,t30135),(6,t30136),(9,t30137)])
theorem t12401_ok : checkTreeNode 11 72 7 [3,1,0,2,0,0,0,5,6,0] [] [] t12401 = true := by
  dsimp only [t12401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30132_ok,t30133_ok,t30134_ok,t30135_ok,t30136_ok,t30137_ok]
  decide +kernel
def t12400 : CertTree := (.dual 10001 [(667,p 0x2aa94940a49c9a241482c518828c2),(666,p 0x2aa94940a49c89a314824418820c2),(1334,p 0x2a4a52)] [])
theorem t12400_ok : checkTreeNode 11 72 7 [3,1,0,2,0,0,6,5,0,0] [] [] t12400 = true := by
  decide +kernel
def t12399 : CertTree := (.branch false t30126 [(2,t30127),(4,t30128),(6,t30129),(8,t30130),(9,t30131)])
theorem t12399_ok : checkTreeNode 11 72 7 [3,1,0,2,0,6,0,5,0,0] [] [] t12399 = true := by
  dsimp only [t12399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30126_ok,t30127_ok,t30128_ok,t30129_ok,t30130_ok,t30131_ok]
  decide +kernel
def t12398 : CertTree := (.dual 9999 [(370,p 0x2aa9494154c831441882c518828c2),(741,p 0x2aa94941544731439882c518828c2),(1111,p 0x5494a4318c),(1852,p 0x2a4a52)] [])
theorem t12398_ok : checkTreeNode 11 72 7 [3,1,0,2,6,0,0,5,0,0] [] [] t12398 = true := by
  decide +kernel
def t12397 : CertTree := (.dual 30 [(1,p 0x2aa9494155511ca40c51852882942),(2,p 0xaaa52505513c62902946),(2,p 0x55529281e79a2948),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t12397_ok : checkTreeNode 11 72 7 [3,1,6,2,0,0,0,5,0,0] [] [] t12397 = true := by
  decide +kernel
def t12396 : CertTree := (.dual 30 [(1,p 0x55529282aaa2394834518828c2),(2,p 0x55529282a89e31482c418820c2),(2,p 0x55529281e79a29481c318818c2),(1,p 0x54a4a479a294a),(9,p 0x5294)] [])
theorem t12396_ok : checkTreeNode 11 72 7 [3,1,0,2,0,0,0,5,0,0] [6] [] t12396 = true := by
  decide +kernel
def t3950 : CertTree := (.branch false t12575 [(2,t12576),(3,t12577),(6,t12578),(7,t12579),(8,t12580),(9,t12581)])
theorem t3950_ok : checkTreeNode 11 72 6 [3,1,0,0,2,5,0,0,0,0] [] [] t3950 = true := by
  dsimp only [t3950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12575_ok,t12576_ok,t12577_ok,t12578_ok,t12579_ok,t12580_ok,t12581_ok]
  decide +kernel
def t3949 : CertTree := (.dual 10000 [(909,p 0x555555448314398834618828c2),(909,p 0xaa689e318c),(909,p 0x2a9a239ce),(909,p 0xaa64210),(1819,p 0x2a4a52)] [])
theorem t3949_ok : checkTreeNode 11 72 6 [3,1,0,5,2,0,0,0,0,0] [] [] t3949 = true := by
  decide +kernel
def t3948 : CertTree := (.dual 10000 [(1111,p 0x5555533c731468a41852082902),(4445,p 0xaa689e318c)] [])
theorem t3948_ok : checkTreeNode 11 72 6 [3,1,5,0,2,0,0,0,0,0] [] [] t3948 = true := by
  decide +kernel
def t3947 : CertTree := (.dual 30 [(1,p 0xaaaaaaa90628f34518828c2),(2,p 0xaaaaaa88e628d2c418820c2),(2,p 0xaaaa9e78c628b1c318818c2),(1,p 0x2a52523c63182108),(9,p 0x5294)] [])
theorem t3947_ok : checkTreeNode 11 72 6 [3,1,0,0,2,0,0,0,0,0] [5] [] t3947 = true := by
  decide +kernel
def t3863 : CertTree := (.branch false t12396 [(2,t12397),(4,t12398),(5,t12399),(6,t12400),(8,t12401),(9,t12402)])
theorem t3863_ok : checkTreeNode 11 72 6 [3,1,0,2,0,0,0,5,0,0] [] [] t3863 = true := by
  dsimp only [t3863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12396_ok,t12397_ok,t12398_ok,t12399_ok,t12400_ok,t12401_ok,t12402_ok]
  decide +kernel
end Pure11L72
