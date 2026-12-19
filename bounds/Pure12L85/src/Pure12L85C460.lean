import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210219 : CertTree := (.conflictDup 0 3 8 11)
theorem t210219_ok : checkTreeNode 12 85 17 [1,2,16,6,5,9,13,10,7,8,4] [] [] t210219 = true := by
  decide +kernel
def t210218 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210218_ok : checkTreeNode 12 85 17 [1,2,0,6,5,9,13,10,7,8,4] [16] [] t210218 = true := by
  decide +kernel
def t208185 : CertTree := (.branch false t210218 [(2,t210219)])
theorem t208185_ok : checkTreeNode 12 85 16 [1,2,0,6,5,9,13,10,7,8,4] [] [] t208185 = true := by
  dsimp only [t208185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210218_ok,t210219_ok]
  decide +kernel
def t201760 : CertTree := (.advance 8 10 t208185)
theorem t201760_ok : checkTreeNode 12 85 15 [1,2,0,6,5,9,13,10,7,8,4] [] [] t201760 = true := by
  dsimp only [t201760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208185_ok]
  decide +kernel
def t186958 : CertTree := (.advance 4 6 t201760)
theorem t186958_ok : checkTreeNode 12 85 14 [1,2,0,6,5,9,13,10,7,8,4] [] [] t186958 = true := by
  dsimp only [t186958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201760_ok]
  decide +kernel
def t186957 : CertTree := (.conflictDup 2 4 8 11)
theorem t186957_ok : checkTreeNode 12 85 14 [1,2,13,6,5,9,0,10,7,8,4] [] [] t186957 = true := by
  decide +kernel
def t186956 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186956_ok : checkTreeNode 12 85 14 [1,2,0,6,5,9,0,10,7,8,4] [13] [] t186956 = true := by
  decide +kernel
def t186955 : CertTree := (.conflictDup 5 7 8 11)
theorem t186955_ok : checkTreeNode 12 85 14 [1,2,0,6,5,9,13,7,10,8,4] [] [] t186955 = true := by
  decide +kernel
def t186954 : CertTree := (.conflictDup 0 4 8 11)
theorem t186954_ok : checkTreeNode 12 85 14 [1,2,13,6,5,9,0,7,10,8,4] [] [] t186954 = true := by
  decide +kernel
def t186953 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186953_ok : checkTreeNode 12 85 14 [1,2,0,6,5,9,0,7,10,8,4] [13] [] t186953 = true := by
  decide +kernel
def t186952 : CertTree := (.conflictDup 3 6 6 8)
theorem t186952_ok : checkTreeNode 12 85 14 [1,2,0,6,5,9,7,13,10,8,4] [] [] t186952 = true := by
  decide +kernel
def t186951 : CertTree := (.conflictDup 0 4 8 11)
theorem t186951_ok : checkTreeNode 12 85 14 [1,2,13,6,5,9,7,0,10,8,4] [] [] t186951 = true := by
  decide +kernel
def t186950 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186950_ok : checkTreeNode 12 85 14 [1,2,0,6,5,9,7,0,10,8,4] [13] [] t186950 = true := by
  decide +kernel
def t158763 : CertTree := (.branch false t186956 [(2,t186957),(6,t186958)])
theorem t158763_ok : checkTreeNode 12 85 13 [1,2,0,6,5,9,0,10,7,8,4] [] [] t158763 = true := by
  dsimp only [t158763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186956_ok,t186957_ok,t186958_ok]
  decide +kernel
def t158762 : CertTree := (.conflictDup 6 8 8 11)
theorem t158762_ok : checkTreeNode 12 85 13 [1,2,0,6,5,10,8,12,7,9,4] [] [] t158762 = true := by
  decide +kernel
def t158761 : CertTree := (.conflictDup 1 4 8 11)
theorem t158761_ok : checkTreeNode 12 85 13 [1,2,12,6,5,10,8,0,7,9,4] [] [] t158761 = true := by
  decide +kernel
def t158760 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158760_ok : checkTreeNode 12 85 13 [1,2,0,6,5,10,8,0,7,9,4] [12] [] t158760 = true := by
  decide +kernel
def t158759 : CertTree := (.branch false t186953 [(2,t186954),(6,t186955)])
theorem t158759_ok : checkTreeNode 12 85 13 [1,2,0,6,5,9,0,7,10,8,4] [] [] t158759 = true := by
  dsimp only [t158759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186953_ok,t186954_ok,t186955_ok]
  decide +kernel
def t158758 : CertTree := (.branch false t186950 [(2,t186951),(7,t186952)])
theorem t158758_ok : checkTreeNode 12 85 13 [1,2,0,6,5,9,7,0,10,8,4] [] [] t158758 = true := by
  dsimp only [t158758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186950_ok,t186951_ok,t186952_ok]
  decide +kernel
def t119567 : CertTree := (.advance 9 11 t158763)
theorem t119567_ok : checkTreeNode 12 85 12 [1,2,0,6,5,9,0,10,7,8,4] [] [] t119567 = true := by
  dsimp only [t119567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158763_ok]
  decide +kernel
def t119566 : CertTree := (.branch false t158760 [(2,t158761),(7,t158762)])
theorem t119566_ok : checkTreeNode 12 85 12 [1,2,0,6,5,10,8,0,7,9,4] [] [] t119566 = true := by
  dsimp only [t119566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158760_ok,t158761_ok,t158762_ok]
  decide +kernel
def t119565 : CertTree := (.advance 9 11 t158759)
theorem t119565_ok : checkTreeNode 12 85 12 [1,2,0,6,5,9,0,7,10,8,4] [] [] t119565 = true := by
  dsimp only [t119565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158759_ok]
  decide +kernel
def t119564 : CertTree := (.advance 9 11 t158758)
theorem t119564_ok : checkTreeNode 12 85 12 [1,2,0,6,5,9,7,0,10,8,4] [] [] t119564 = true := by
  dsimp only [t119564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158758_ok]
  decide +kernel
def t81763 : CertTree := (.conflictDup 6 8 8 11)
theorem t81763_ok : checkTreeNode 12 85 11 [1,2,0,6,5,0,10,9,7,8,4] [] [] t81763 = true := by
  decide +kernel
def t81762 : CertTree := (.conflictDup 4 6 8 10)
theorem t81762_ok : checkTreeNode 12 85 11 [1,2,0,6,5,10,0,9,7,8,4] [] [] t81762 = true := by
  decide +kernel
def t81761 : CertTree := (.conflictDup 1 3 9 11)
theorem t81761_ok : checkTreeNode 12 85 11 [1,2,10,6,5,0,0,9,7,8,4] [] [] t81761 = true := by
  decide +kernel
def t81760 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t81760_ok : checkTreeNode 12 85 11 [1,2,0,6,5,0,0,9,7,8,4] [10] [] t81760 = true := by
  decide +kernel
def t81759 : CertTree := (.conflictDup 6 8 8 11)
theorem t81759_ok : checkTreeNode 12 85 11 [1,2,0,6,5,0,9,10,7,8,4] [] [] t81759 = true := by
  decide +kernel
def t81758 : CertTree := (.conflictDup 5 7 8 11)
theorem t81758_ok : checkTreeNode 12 85 11 [1,2,0,6,5,10,9,0,7,8,4] [] [] t81758 = true := by
  decide +kernel
def t81757 : CertTree := (.conflictDup 1 3 9 11)
theorem t81757_ok : checkTreeNode 12 85 11 [1,2,10,6,5,0,9,0,7,8,4] [] [] t81757 = true := by
  decide +kernel
def t81756 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t81756_ok : checkTreeNode 12 85 11 [1,2,0,6,5,0,9,0,7,8,4] [10] [] t81756 = true := by
  decide +kernel
def t81755 : CertTree := (.advance 3 5 t119567)
theorem t81755_ok : checkTreeNode 12 85 11 [1,2,0,6,5,9,0,10,7,8,4] [] [] t81755 = true := by
  dsimp only [t81755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119567_ok]
  decide +kernel
def t81754 : CertTree := (.conflictDup 5 7 8 11)
theorem t81754_ok : checkTreeNode 12 85 11 [1,2,0,6,5,9,10,0,7,8,4] [] [] t81754 = true := by
  decide +kernel
def t81753 : CertTree := (.conflictDup 1 3 9 11)
theorem t81753_ok : checkTreeNode 12 85 11 [1,2,10,6,5,9,0,0,7,8,4] [] [] t81753 = true := by
  decide +kernel
def t81752 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t81752_ok : checkTreeNode 12 85 11 [1,2,0,6,5,9,0,0,7,8,4] [10] [] t81752 = true := by
  decide +kernel
def t81751 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t81751_ok : checkTreeNode 12 85 11 [1,2,0,6,5,0,10,8,7,9,4] [] [] t81751 = true := by
  decide +kernel
def t81750 : CertTree := (.conflictDup 4 6 7 9)
theorem t81750_ok : checkTreeNode 12 85 11 [1,2,0,6,5,10,0,8,7,9,4] [] [] t81750 = true := by
  decide +kernel
def t81749 : CertTree := (.conflictDup 0 3 9 11)
theorem t81749_ok : checkTreeNode 12 85 11 [1,2,10,6,5,0,0,8,7,9,4] [] [] t81749 = true := by
  decide +kernel
def t81748 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t81748_ok : checkTreeNode 12 85 11 [1,2,0,6,5,0,0,8,7,9,4] [10] [] t81748 = true := by
  decide +kernel
def t81747 : CertTree := (.conflictDup 4 6 9 11)
theorem t81747_ok : checkTreeNode 12 85 11 [1,2,0,6,5,9,0,8,7,10,4] [] [] t81747 = true := by
  decide +kernel
def t81746 : CertTree := (.dual 9998 [(357,p 0x172d4916a40b51c5a8c34618830c2),(476,p 0x5cb5245a9034618830c2),(3572,p 0x5294)] [])
theorem t81746_ok : checkTreeNode 12 85 11 [1,2,0,6,5,9,10,8,7,0,4] [] [] t81746 = true := by
  decide +kernel
def t81745 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t81745_ok : checkTreeNode 12 85 11 [1,2,10,6,5,9,0,8,7,0,4] [] [] t81745 = true := by
  decide +kernel
def t81744 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t81744_ok : checkTreeNode 12 85 11 [1,2,0,6,5,9,0,8,7,0,4] [10] [] t81744 = true := by
  decide +kernel
def t81743 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t81743_ok : checkTreeNode 12 85 11 [1,2,0,6,5,0,8,10,7,9,4] [] [] t81743 = true := by
  decide +kernel
def t81742 : CertTree := (.advance 3 5 t119566)
theorem t81742_ok : checkTreeNode 12 85 11 [1,2,0,6,5,10,8,0,7,9,4] [] [] t81742 = true := by
  dsimp only [t81742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119566_ok]
  decide +kernel
def t81741 : CertTree := (.conflictDup 0 3 9 11)
theorem t81741_ok : checkTreeNode 12 85 11 [1,2,10,6,5,0,8,0,7,9,4] [] [] t81741 = true := by
  decide +kernel
def t81740 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t81740_ok : checkTreeNode 12 85 11 [1,2,0,6,5,0,8,0,7,9,4] [10] [] t81740 = true := by
  decide +kernel
def t81739 : CertTree := (.conflictDup 4 6 9 11)
theorem t81739_ok : checkTreeNode 12 85 11 [1,2,0,6,5,9,8,0,7,10,4] [] [] t81739 = true := by
  decide +kernel
def t81738 : CertTree := (.conflictDup 5 7 7 9)
theorem t81738_ok : checkTreeNode 12 85 11 [1,2,0,6,5,9,8,10,7,0,4] [] [] t81738 = true := by
  decide +kernel
def t81737 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a),(1,p 0x2e5a925c941c420c),(2,p 0x2e5a925c841c420c),(3,p 0x172d4922420e),(1,p 0xb5284210)] [])
theorem t81737_ok : checkTreeNode 12 85 11 [1,2,10,6,5,9,8,0,7,0,4] [] [] t81737 = true := by
  decide +kernel
def t81736 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t81736_ok : checkTreeNode 12 85 11 [1,2,0,6,5,9,8,0,7,0,4] [10] [] t81736 = true := by
  decide +kernel
def t81735 : CertTree := (.conflictDup 6 8 8 10)
theorem t81735_ok : checkTreeNode 12 85 11 [1,2,0,6,5,0,10,7,9,8,4] [] [] t81735 = true := by
  decide +kernel
def t81734 : CertTree := (.conflictDup 3 6 8 11)
theorem t81734_ok : checkTreeNode 12 85 11 [1,2,0,6,5,10,0,7,9,8,4] [] [] t81734 = true := by
  decide +kernel
def t81733 : CertTree := (.conflictDup 1 3 9 11)
theorem t81733_ok : checkTreeNode 12 85 11 [1,2,10,6,5,0,0,7,9,8,4] [] [] t81733 = true := by
  decide +kernel
def t81732 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t81732_ok : checkTreeNode 12 85 11 [1,2,0,6,5,0,0,7,9,8,4] [10] [] t81732 = true := by
  decide +kernel
def t81731 : CertTree := (.advance 3 5 t119565)
theorem t81731_ok : checkTreeNode 12 85 11 [1,2,0,6,5,9,0,7,10,8,4] [] [] t81731 = true := by
  dsimp only [t81731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119565_ok]
  decide +kernel
def t81730 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t81730_ok : checkTreeNode 12 85 11 [1,2,0,6,5,9,10,7,0,8,4] [] [] t81730 = true := by
  decide +kernel
def t81729 : CertTree := (.conflictDup 1 3 9 11)
theorem t81729_ok : checkTreeNode 12 85 11 [1,2,10,6,5,9,0,7,0,8,4] [] [] t81729 = true := by
  decide +kernel
def t81728 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t81728_ok : checkTreeNode 12 85 11 [1,2,0,6,5,9,0,7,0,8,4] [10] [] t81728 = true := by
  decide +kernel
def t81727 : CertTree := (.conflictDup 6 8 8 10)
theorem t81727_ok : checkTreeNode 12 85 11 [1,2,0,6,5,0,10,7,8,9,4] [] [] t81727 = true := by
  decide +kernel
def t81726 : CertTree := (.conflictDup 3 6 8 11)
theorem t81726_ok : checkTreeNode 12 85 11 [1,2,0,6,5,10,0,7,8,9,4] [] [] t81726 = true := by
  decide +kernel
def t81725 : CertTree := (.conflictDup 0 3 9 11)
theorem t81725_ok : checkTreeNode 12 85 11 [1,2,10,6,5,0,0,7,8,9,4] [] [] t81725 = true := by
  decide +kernel
def t81724 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t81724_ok : checkTreeNode 12 85 11 [1,2,0,6,5,0,0,7,8,9,4] [10] [] t81724 = true := by
  decide +kernel
def t81723 : CertTree := (.conflictDup 6 8 8 10)
theorem t81723_ok : checkTreeNode 12 85 11 [1,2,0,6,5,0,7,10,9,8,4] [] [] t81723 = true := by
  decide +kernel
def t81722 : CertTree := (.conflictDup 3 6 8 11)
theorem t81722_ok : checkTreeNode 12 85 11 [1,2,0,6,5,10,7,0,9,8,4] [] [] t81722 = true := by
  decide +kernel
def t81721 : CertTree := (.conflictDup 1 3 9 11)
theorem t81721_ok : checkTreeNode 12 85 11 [1,2,10,6,5,0,7,0,9,8,4] [] [] t81721 = true := by
  decide +kernel
def t81720 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t81720_ok : checkTreeNode 12 85 11 [1,2,0,6,5,0,7,0,9,8,4] [10] [] t81720 = true := by
  decide +kernel
def t81719 : CertTree := (.advance 3 5 t119564)
theorem t81719_ok : checkTreeNode 12 85 11 [1,2,0,6,5,9,7,0,10,8,4] [] [] t81719 = true := by
  dsimp only [t81719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119564_ok]
  decide +kernel
def t81718 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t81718_ok : checkTreeNode 12 85 11 [1,2,0,6,5,9,7,10,0,8,4] [] [] t81718 = true := by
  decide +kernel
def t81717 : CertTree := (.conflictDup 1 3 9 11)
theorem t81717_ok : checkTreeNode 12 85 11 [1,2,10,6,5,9,7,0,0,8,4] [] [] t81717 = true := by
  decide +kernel
def t81716 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t81716_ok : checkTreeNode 12 85 11 [1,2,0,6,5,9,7,0,0,8,4] [10] [] t81716 = true := by
  decide +kernel
def t81715 : CertTree := (.conflictDup 6 8 8 10)
theorem t81715_ok : checkTreeNode 12 85 11 [1,2,0,6,5,0,7,10,8,9,4] [] [] t81715 = true := by
  decide +kernel
def t81714 : CertTree := (.conflictDup 3 6 8 11)
theorem t81714_ok : checkTreeNode 12 85 11 [1,2,0,6,5,10,7,0,8,9,4] [] [] t81714 = true := by
  decide +kernel
def t81713 : CertTree := (.conflictDup 0 3 9 11)
theorem t81713_ok : checkTreeNode 12 85 11 [1,2,10,6,5,0,7,0,8,9,4] [] [] t81713 = true := by
  decide +kernel
def t81712 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t81712_ok : checkTreeNode 12 85 11 [1,2,0,6,5,0,7,0,8,9,4] [10] [] t81712 = true := by
  decide +kernel
def t45938 : CertTree := (.branch false t81760 [(2,t81761),(5,t81762),(6,t81763)])
theorem t45938_ok : checkTreeNode 12 85 10 [1,2,0,6,5,0,0,9,7,8,4] [] [] t45938 = true := by
  dsimp only [t45938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81760_ok,t81761_ok,t81762_ok,t81763_ok]
  decide +kernel
def t45937 : CertTree := (.branch false t81756 [(2,t81757),(5,t81758),(7,t81759)])
theorem t45937_ok : checkTreeNode 12 85 10 [1,2,0,6,5,0,9,0,7,8,4] [] [] t45937 = true := by
  dsimp only [t45937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81756_ok,t81757_ok,t81758_ok,t81759_ok]
  decide +kernel
def t45936 : CertTree := (.branch false t81752 [(2,t81753),(6,t81754),(7,t81755)])
theorem t45936_ok : checkTreeNode 12 85 10 [1,2,0,6,5,9,0,0,7,8,4] [] [] t45936 = true := by
  dsimp only [t45936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81752_ok,t81753_ok,t81754_ok,t81755_ok]
  decide +kernel
def t45935 : CertTree := (.conflictDup 0 3 9 11)
theorem t45935_ok : checkTreeNode 12 85 10 [1,2,9,6,5,0,0,0,7,8,4] [] [] t45935 = true := by
  decide +kernel
def t45934 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t45934_ok : checkTreeNode 12 85 10 [1,2,0,6,5,0,0,0,7,8,4] [9] [] t45934 = true := by
  decide +kernel
def t45933 : CertTree := (.branch false t81748 [(2,t81749),(5,t81750),(6,t81751)])
theorem t45933_ok : checkTreeNode 12 85 10 [1,2,0,6,5,0,0,8,7,9,4] [] [] t45933 = true := by
  dsimp only [t45933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81748_ok,t81749_ok,t81750_ok,t81751_ok]
  decide +kernel
def t45932 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t45932_ok : checkTreeNode 12 85 10 [1,2,0,6,5,0,9,8,7,0,4] [] [] t45932 = true := by
  decide +kernel
def t45931 : CertTree := (.branch false t81744 [(2,t81745),(6,t81746),(9,t81747)])
theorem t45931_ok : checkTreeNode 12 85 10 [1,2,0,6,5,9,0,8,7,0,4] [] [] t45931 = true := by
  dsimp only [t45931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81744_ok,t81745_ok,t81746_ok,t81747_ok]
  decide +kernel
def t45930 : CertTree := (.conflictDup 2 4 7 9)
theorem t45930_ok : checkTreeNode 12 85 10 [1,2,9,6,5,0,0,8,7,0,4] [] [] t45930 = true := by
  decide +kernel
def t45929 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t45929_ok : checkTreeNode 12 85 10 [1,2,0,6,5,0,0,8,7,0,4] [9] [] t45929 = true := by
  decide +kernel
def t45928 : CertTree := (.branch false t81740 [(2,t81741),(5,t81742),(7,t81743)])
theorem t45928_ok : checkTreeNode 12 85 10 [1,2,0,6,5,0,8,0,7,9,4] [] [] t45928 = true := by
  dsimp only [t45928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81740_ok,t81741_ok,t81742_ok,t81743_ok]
  decide +kernel
def t45927 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t45927_ok : checkTreeNode 12 85 10 [1,2,0,6,5,0,8,9,7,0,4] [] [] t45927 = true := by
  decide +kernel
def t45926 : CertTree := (.branch false t81736 [(2,t81737),(7,t81738),(9,t81739)])
theorem t45926_ok : checkTreeNode 12 85 10 [1,2,0,6,5,9,8,0,7,0,4] [] [] t45926 = true := by
  dsimp only [t45926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81736_ok,t81737_ok,t81738_ok,t81739_ok]
  decide +kernel
def t45925 : CertTree := (.conflictDup 1 3 3 5)
theorem t45925_ok : checkTreeNode 12 85 10 [1,2,9,6,5,0,8,0,7,0,4] [] [] t45925 = true := by
  decide +kernel
def t45924 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t45924_ok : checkTreeNode 12 85 10 [1,2,0,6,5,0,8,0,7,0,4] [9] [] t45924 = true := by
  decide +kernel
def t45923 : CertTree := (.conflictDup 4 6 9 11)
theorem t45923_ok : checkTreeNode 12 85 10 [1,2,0,6,5,8,0,0,7,9,4] [] [] t45923 = true := by
  decide +kernel
def t45922 : CertTree := (.dual 9998 [(556,p 0xb96a48b520b92730939441c834618830c2),(277,p 0xb96a48b520a92730839439c834618830c2)] [])
theorem t45922_ok : checkTreeNode 12 85 10 [1,2,0,6,5,8,0,9,7,0,4] [] [] t45922 = true := by
  decide +kernel
def t45921 : CertTree := (.dual 9997 [(417,p 0xb96a4972d07128309414420834618830c2),(416,p 0xb96a4972907128308414420834618830c2)] [])
theorem t45921_ok : checkTreeNode 12 85 10 [1,2,0,6,5,8,9,0,7,0,4] [] [] t45921 = true := by
  decide +kernel
def t45920 : CertTree := (.conflictDup 1 3 3 5)
theorem t45920_ok : checkTreeNode 12 85 10 [1,2,9,6,5,8,0,0,7,0,4] [] [] t45920 = true := by
  decide +kernel
def t45919 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t45919_ok : checkTreeNode 12 85 10 [1,2,0,6,5,8,0,0,7,0,4] [9] [] t45919 = true := by
  decide +kernel
def t45918 : CertTree := (.branch false t81732 [(2,t81733),(5,t81734),(6,t81735)])
theorem t45918_ok : checkTreeNode 12 85 10 [1,2,0,6,5,0,0,7,9,8,4] [] [] t45918 = true := by
  dsimp only [t45918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81732_ok,t81733_ok,t81734_ok,t81735_ok]
  decide +kernel
def t45917 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t45917_ok : checkTreeNode 12 85 10 [1,2,0,6,5,0,9,7,0,8,4] [] [] t45917 = true := by
  decide +kernel
def t45916 : CertTree := (.branch false t81728 [(2,t81729),(6,t81730),(8,t81731)])
theorem t45916_ok : checkTreeNode 12 85 10 [1,2,0,6,5,9,0,7,0,8,4] [] [] t45916 = true := by
  dsimp only [t45916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81728_ok,t81729_ok,t81730_ok,t81731_ok]
  decide +kernel
def t45915 : CertTree := (.conflictDup 0 3 9 11)
theorem t45915_ok : checkTreeNode 12 85 10 [1,2,9,6,5,0,0,7,0,8,4] [] [] t45915 = true := by
  decide +kernel
def t45914 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t45914_ok : checkTreeNode 12 85 10 [1,2,0,6,5,0,0,7,0,8,4] [9] [] t45914 = true := by
  decide +kernel
def t45913 : CertTree := (.branch false t81724 [(2,t81725),(5,t81726),(6,t81727)])
theorem t45913_ok : checkTreeNode 12 85 10 [1,2,0,6,5,0,0,7,8,9,4] [] [] t45913 = true := by
  dsimp only [t45913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81724_ok,t81725_ok,t81726_ok,t81727_ok]
  decide +kernel
def t45912 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t45912_ok : checkTreeNode 12 85 10 [1,2,0,6,5,0,9,7,8,0,4] [] [] t45912 = true := by
  decide +kernel
def t45911 : CertTree := (.dual 9998 [(556,p 0xb96a48b520b92730939441c834618830c2),(277,p 0xb96a48b520a92730839439c834618830c2)] [])
theorem t45911_ok : checkTreeNode 12 85 10 [1,2,0,6,5,9,0,7,8,0,4] [] [] t45911 = true := by
  decide +kernel
def t45910 : CertTree := (.conflictDup 2 4 7 9)
theorem t45910_ok : checkTreeNode 12 85 10 [1,2,9,6,5,0,0,7,8,0,4] [] [] t45910 = true := by
  decide +kernel
def t45909 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t45909_ok : checkTreeNode 12 85 10 [1,2,0,6,5,0,0,7,8,0,4] [9] [] t45909 = true := by
  decide +kernel
def t45908 : CertTree := (.branch false t81720 [(2,t81721),(5,t81722),(7,t81723)])
theorem t45908_ok : checkTreeNode 12 85 10 [1,2,0,6,5,0,7,0,9,8,4] [] [] t45908 = true := by
  dsimp only [t45908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81720_ok,t81721_ok,t81722_ok,t81723_ok]
  decide +kernel
def t45907 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t45907_ok : checkTreeNode 12 85 10 [1,2,0,6,5,0,7,9,0,8,4] [] [] t45907 = true := by
  decide +kernel
def t45906 : CertTree := (.branch false t81716 [(2,t81717),(7,t81718),(8,t81719)])
theorem t45906_ok : checkTreeNode 12 85 10 [1,2,0,6,5,9,7,0,0,8,4] [] [] t45906 = true := by
  dsimp only [t45906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81716_ok,t81717_ok,t81718_ok,t81719_ok]
  decide +kernel
def t45905 : CertTree := (.conflictDup 0 3 9 11)
theorem t45905_ok : checkTreeNode 12 85 10 [1,2,9,6,5,0,7,0,0,8,4] [] [] t45905 = true := by
  decide +kernel
def t45904 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t45904_ok : checkTreeNode 12 85 10 [1,2,0,6,5,0,7,0,0,8,4] [9] [] t45904 = true := by
  decide +kernel
def t45903 : CertTree := (.branch false t81712 [(2,t81713),(5,t81714),(7,t81715)])
theorem t45903_ok : checkTreeNode 12 85 10 [1,2,0,6,5,0,7,0,8,9,4] [] [] t45903 = true := by
  dsimp only [t45903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81712_ok,t81713_ok,t81714_ok,t81715_ok]
  decide +kernel
def t45902 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t45902_ok : checkTreeNode 12 85 10 [1,2,0,6,5,0,7,9,8,0,4] [] [] t45902 = true := by
  decide +kernel
def t45901 : CertTree := (.dual 9997 [(417,p 0xb96a4972d07128309414420834618830c2),(416,p 0xb96a4972907128308414420834618830c2)] [])
theorem t45901_ok : checkTreeNode 12 85 10 [1,2,0,6,5,9,7,0,8,0,4] [] [] t45901 = true := by
  decide +kernel
def t45900 : CertTree := (.conflictDup 1 3 3 5)
theorem t45900_ok : checkTreeNode 12 85 10 [1,2,9,6,5,0,7,0,8,0,4] [] [] t45900 = true := by
  decide +kernel
def t45899 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t45899_ok : checkTreeNode 12 85 10 [1,2,0,6,5,0,7,0,8,0,4] [9] [] t45899 = true := by
  decide +kernel
def t23360 : CertTree := (.branch false t45934 [(2,t45935),(5,t45936),(6,t45937),(7,t45938)])
theorem t23360_ok : checkTreeNode 12 85 9 [1,2,0,6,5,0,0,0,7,8,4] [] [] t23360 = true := by
  dsimp only [t23360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45934_ok,t45935_ok,t45936_ok,t45937_ok,t45938_ok]
  decide +kernel
def t23359 : CertTree := (.branch false t45929 [(2,t45930),(5,t45931),(6,t45932),(9,t45933)])
theorem t23359_ok : checkTreeNode 12 85 9 [1,2,0,6,5,0,0,8,7,0,4] [] [] t23359 = true := by
  dsimp only [t23359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45929_ok,t45930_ok,t45931_ok,t45932_ok,t45933_ok]
  decide +kernel
def t23358 : CertTree := (.branch false t45924 [(2,t45925),(5,t45926),(7,t45927),(9,t45928)])
theorem t23358_ok : checkTreeNode 12 85 9 [1,2,0,6,5,0,8,0,7,0,4] [] [] t23358 = true := by
  dsimp only [t23358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45924_ok,t45925_ok,t45926_ok,t45927_ok,t45928_ok]
  decide +kernel
def t23357 : CertTree := (.branch false t45919 [(2,t45920),(6,t45921),(7,t45922),(9,t45923)])
theorem t23357_ok : checkTreeNode 12 85 9 [1,2,0,6,5,8,0,0,7,0,4] [] [] t23357 = true := by
  dsimp only [t23357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45919_ok,t45920_ok,t45921_ok,t45922_ok,t45923_ok]
  decide +kernel
def t23356 : CertTree := (.conflictDup 0 3 3 5)
theorem t23356_ok : checkTreeNode 12 85 9 [1,2,8,6,5,0,0,0,7,0,4] [] [] t23356 = true := by
  decide +kernel
def t23355 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t23355_ok : checkTreeNode 12 85 9 [1,2,0,6,5,0,0,0,7,0,4] [8] [] t23355 = true := by
  decide +kernel
def t23354 : CertTree := (.branch false t45914 [(2,t45915),(5,t45916),(6,t45917),(8,t45918)])
theorem t23354_ok : checkTreeNode 12 85 9 [1,2,0,6,5,0,0,7,0,8,4] [] [] t23354 = true := by
  dsimp only [t23354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45914_ok,t45915_ok,t45916_ok,t45917_ok,t45918_ok]
  decide +kernel
def t23353 : CertTree := (.branch false t45909 [(2,t45910),(5,t45911),(6,t45912),(9,t45913)])
theorem t23353_ok : checkTreeNode 12 85 9 [1,2,0,6,5,0,0,7,8,0,4] [] [] t23353 = true := by
  dsimp only [t23353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45909_ok,t45910_ok,t45911_ok,t45912_ok,t45913_ok]
  decide +kernel
def t23352 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t23352_ok : checkTreeNode 12 85 9 [1,2,0,6,5,0,8,7,0,0,4] [] [] t23352 = true := by
  decide +kernel
def t23351 : CertTree := (.dual 9997 [(833,p 0x175cb4a0a92730839441c834618830c2),(834,p 0x5c94a439ce),(1666,p 0x2a4a52)] [])
theorem t23351_ok : checkTreeNode 12 85 9 [1,2,0,6,5,8,0,7,0,0,4] [] [] t23351 = true := by
  decide +kernel
def t23350 : CertTree := (.conflictDup 0 3 3 5)
theorem t23350_ok : checkTreeNode 12 85 9 [1,2,8,6,5,0,0,7,0,0,4] [] [] t23350 = true := by
  decide +kernel
def t23349 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t23349_ok : checkTreeNode 12 85 9 [1,2,0,6,5,0,0,7,0,0,4] [8] [] t23349 = true := by
  decide +kernel
def t23348 : CertTree := (.branch false t45904 [(2,t45905),(5,t45906),(7,t45907),(8,t45908)])
theorem t23348_ok : checkTreeNode 12 85 9 [1,2,0,6,5,0,7,0,0,8,4] [] [] t23348 = true := by
  dsimp only [t23348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45904_ok,t45905_ok,t45906_ok,t45907_ok,t45908_ok]
  decide +kernel
def t23347 : CertTree := (.branch false t45899 [(2,t45900),(5,t45901),(7,t45902),(9,t45903)])
theorem t23347_ok : checkTreeNode 12 85 9 [1,2,0,6,5,0,7,0,8,0,4] [] [] t23347 = true := by
  dsimp only [t23347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45899_ok,t45900_ok,t45901_ok,t45902_ok,t45903_ok]
  decide +kernel
def t23346 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t23346_ok : checkTreeNode 12 85 9 [1,2,0,6,5,0,7,8,0,0,4] [] [] t23346 = true := by
  decide +kernel
def t23345 : CertTree := (.dual 10003 [(370,p 0x175d72d0714830941442083c718838c2),(371,p 0x175d72d07128309414420834618830c2),(1481,p 0x2a4a52)] [])
theorem t23345_ok : checkTreeNode 12 85 9 [1,2,0,6,5,8,7,0,0,0,4] [] [] t23345 = true := by
  decide +kernel
def t23344 : CertTree := (.conflictDup 0 3 3 5)
theorem t23344_ok : checkTreeNode 12 85 9 [1,2,8,6,5,0,7,0,0,0,4] [] [] t23344 = true := by
  decide +kernel
def t23343 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t23343_ok : checkTreeNode 12 85 9 [1,2,0,6,5,0,7,0,0,0,4] [8] [] t23343 = true := by
  decide +kernel
def t11259 : CertTree := (.conflictDup 3 5 9 11)
theorem t11259_ok : checkTreeNode 12 85 8 [1,2,0,6,5,0,0,0,0,7,4] [] [] t11259 = true := by
  decide +kernel
def t11258 : CertTree := (.branch false t23355 [(2,t23356),(5,t23357),(6,t23358),(7,t23359),(9,t23360)])
theorem t11258_ok : checkTreeNode 12 85 8 [1,2,0,6,5,0,0,0,7,0,4] [] [] t11258 = true := by
  dsimp only [t11258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23355_ok,t23356_ok,t23357_ok,t23358_ok,t23359_ok,t23360_ok]
  decide +kernel
def t11257 : CertTree := (.branch false t23349 [(2,t23350),(5,t23351),(6,t23352),(8,t23353),(9,t23354)])
theorem t11257_ok : checkTreeNode 12 85 8 [1,2,0,6,5,0,0,7,0,0,4] [] [] t11257 = true := by
  dsimp only [t11257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23349_ok,t23350_ok,t23351_ok,t23352_ok,t23353_ok,t23354_ok]
  decide +kernel
def t11256 : CertTree := (.branch false t23343 [(2,t23344),(5,t23345),(7,t23346),(8,t23347),(9,t23348)])
theorem t11256_ok : checkTreeNode 12 85 8 [1,2,0,6,5,0,7,0,0,0,4] [] [] t11256 = true := by
  dsimp only [t11256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23343_ok,t23344_ok,t23345_ok,t23346_ok,t23347_ok,t23348_ok]
  decide +kernel
def t11255 : CertTree := (.dual 10001 [(455,p 0x2ebaea92730839441c834618830c2),(454,p 0x2ebae990730839439c834518828c2),(1364,p 0x2e9a239ce),(1363,p 0x2a4a52)] [])
theorem t11255_ok : checkTreeNode 12 85 8 [1,2,0,6,5,7,0,0,0,0,4] [] [] t11255 = true := by
  decide +kernel
def t11254 : CertTree := (.dual 48 [(2,p 0xbaebae99062873103186),(1,p 0x5d75d34473143188),(2,p 0x5d75d14473143188),(3,p 0x2eba289e318a),(1,p 0xb52889e318c)] [])
theorem t11254_ok : checkTreeNode 12 85 8 [1,2,7,6,5,0,0,0,0,0,4] [] [] t11254 = true := by
  decide +kernel
def t11253 : CertTree := (.dual 48 [(2,p 0x5d75d74c8314398834518828c2),(1,p 0x5d75d344731431882c418820c2),(2,p 0x5d75d1447314318824418820c2),(3,p 0x2eba289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t11253_ok : checkTreeNode 12 85 8 [1,2,0,6,5,0,0,0,0,0,4] [7] [] t11253 = true := by
  decide +kernel
def t4558 : CertTree := (.branch false t11253 [(2,t11254),(5,t11255),(6,t11256),(7,t11257),(8,t11258),(9,t11259)])
theorem t4558_ok : checkTreeNode 12 85 7 [1,2,0,6,5,0,0,0,0,0,4] [] [] t4558 = true := by
  dsimp only [t4558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11253_ok,t11254_ok,t11255_ok,t11256_ok,t11257_ok,t11258_ok,t11259_ok]
  decide +kernel
end Pure12L85
