import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210461 : CertTree := (.conflictDup 0 4 8 11)
theorem t210461_ok : checkTreeNode 12 85 17 [1,3,9,11,14,5,10,7,16,6,2] [] [] t210461 = true := by
  decide +kernel
def t210460 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210460_ok : checkTreeNode 12 85 17 [1,3,9,11,14,5,10,7,0,6,2] [16] [] t210460 = true := by
  decide +kernel
def t208994 : CertTree := (.branch false t210460 [(8,t210461)])
theorem t208994_ok : checkTreeNode 12 85 16 [1,3,9,11,14,5,10,7,0,6,2] [] [] t208994 = true := by
  dsimp only [t208994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210460_ok,t210461_ok]
  decide +kernel
def t204315 : CertTree := (.conflictDup 4 6 8 11)
theorem t204315_ok : checkTreeNode 12 85 15 [1,3,0,6,14,7,5,8,10,9,2] [] [] t204315 = true := by
  decide +kernel
def t204314 : CertTree := (.conflictDup 0 3 7 9)
theorem t204314_ok : checkTreeNode 12 85 15 [1,3,14,6,0,7,5,8,10,9,2] [] [] t204314 = true := by
  decide +kernel
def t204313 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t204313_ok : checkTreeNode 12 85 15 [1,3,0,6,0,7,5,8,10,9,2] [14] [] t204313 = true := by
  decide +kernel
def t204312 : CertTree := (.conflictDup 3 6 8 10)
theorem t204312_ok : checkTreeNode 12 85 15 [1,3,0,6,10,7,5,8,14,9,2] [] [] t204312 = true := by
  decide +kernel
def t204311 : CertTree := (.conflictDup 2 4 5 8)
theorem t204311_ok : checkTreeNode 12 85 15 [1,3,14,6,10,7,5,8,0,9,2] [] [] t204311 = true := by
  decide +kernel
def t204310 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204310_ok : checkTreeNode 12 85 15 [1,3,0,6,10,7,5,8,0,9,2] [14] [] t204310 = true := by
  decide +kernel
def t204303 : CertTree := (.conflictDup 5 8 8 11)
theorem t204303_ok : checkTreeNode 12 85 15 [1,3,9,11,0,5,10,7,14,6,2] [] [] t204303 = true := by
  decide +kernel
def t204302 : CertTree := (.advance 5 7 t208994)
theorem t204302_ok : checkTreeNode 12 85 15 [1,3,9,11,14,5,10,7,0,6,2] [] [] t204302 = true := by
  dsimp only [t204302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208994_ok]
  decide +kernel
def t204301 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t204301_ok : checkTreeNode 12 85 15 [1,3,9,11,0,5,10,7,0,6,2] [14] [] t204301 = true := by
  decide +kernel
def t204300 : CertTree := (.conflictDup 5 7 8 11)
theorem t204300_ok : checkTreeNode 12 85 15 [1,3,9,0,10,5,14,7,11,6,2] [] [] t204300 = true := by
  decide +kernel
def t204299 : CertTree := (.conflictDup 1 4 7 11)
theorem t204299_ok : checkTreeNode 12 85 15 [1,3,9,14,10,5,0,7,11,6,2] [] [] t204299 = true := by
  decide +kernel
def t204298 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t204298_ok : checkTreeNode 12 85 15 [1,3,9,0,10,5,0,7,11,6,2] [14] [] t204298 = true := by
  decide +kernel
def t204297 : CertTree := (.conflictDup 2 4 8 10)
theorem t204297_ok : checkTreeNode 12 85 15 [1,3,9,11,10,5,0,7,14,6,2] [] [] t204297 = true := by
  decide +kernel
def t204296 : CertTree := (.conflictDup 3 5 6 8)
theorem t204296_ok : checkTreeNode 12 85 15 [1,3,9,11,10,5,14,7,0,6,2] [] [] t204296 = true := by
  decide +kernel
def t204295 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t204295_ok : checkTreeNode 12 85 15 [1,3,9,11,10,5,0,7,0,6,2] [14] [] t204295 = true := by
  decide +kernel
def t204294 : CertTree := (.conflictDup 1 4 8 11)
theorem t204294_ok : checkTreeNode 12 85 15 [1,3,9,10,11,5,0,7,14,6,2] [] [] t204294 = true := by
  decide +kernel
def t204293 : CertTree := (.conflictDup 3 5 6 8)
theorem t204293_ok : checkTreeNode 12 85 15 [1,3,9,10,11,5,14,7,0,6,2] [] [] t204293 = true := by
  decide +kernel
def t204292 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t204292_ok : checkTreeNode 12 85 15 [1,3,9,10,11,5,0,7,0,6,2] [14] [] t204292 = true := by
  decide +kernel
def t192982 : CertTree := (.conflictDup 3 5 8 11)
theorem t192982_ok : checkTreeNode 12 85 14 [1,3,0,6,13,7,5,11,9,8,2] [] [] t192982 = true := by
  decide +kernel
def t192981 : CertTree := (.conflictDup 2 4 8 11)
theorem t192981_ok : checkTreeNode 12 85 14 [1,3,13,6,0,7,5,11,9,8,2] [] [] t192981 = true := by
  decide +kernel
def t192980 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192980_ok : checkTreeNode 12 85 14 [1,3,0,6,0,7,5,11,9,8,2] [13] [] t192980 = true := by
  decide +kernel
def t192979 : CertTree := (.conflictDup 4 7 8 11)
theorem t192979_ok : checkTreeNode 12 85 14 [1,3,0,6,11,7,5,9,13,8,2] [] [] t192979 = true := by
  decide +kernel
def t192978 : CertTree := (.conflictDup 0 4 4 7)
theorem t192978_ok : checkTreeNode 12 85 14 [1,3,13,6,11,7,5,9,0,8,2] [] [] t192978 = true := by
  decide +kernel
def t192977 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192977_ok : checkTreeNode 12 85 14 [1,3,0,6,11,7,5,9,0,8,2] [13] [] t192977 = true := by
  decide +kernel
def t192976 : CertTree := (.conflictDup 3 5 8 11)
theorem t192976_ok : checkTreeNode 12 85 14 [1,3,0,6,13,7,5,10,8,9,2] [] [] t192976 = true := by
  decide +kernel
def t192975 : CertTree := (.conflictDup 2 4 8 11)
theorem t192975_ok : checkTreeNode 12 85 14 [1,3,13,6,0,7,5,10,8,9,2] [] [] t192975 = true := by
  decide +kernel
def t192974 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192974_ok : checkTreeNode 12 85 14 [1,3,0,6,0,7,5,10,8,9,2] [13] [] t192974 = true := by
  decide +kernel
def t192973 : CertTree := (.branch false t204313 [(2,t204314),(4,t204315)])
theorem t192973_ok : checkTreeNode 12 85 14 [1,3,0,6,0,7,5,8,10,9,2] [] [] t192973 = true := by
  dsimp only [t192973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204313_ok,t204314_ok,t204315_ok]
  decide +kernel
def t192972 : CertTree := (.branch false t204310 [(2,t204311),(8,t204312)])
theorem t192972_ok : checkTreeNode 12 85 14 [1,3,0,6,10,7,5,8,0,9,2] [] [] t192972 = true := by
  dsimp only [t192972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204310_ok,t204311_ok,t204312_ok]
  decide +kernel
def t192954 : CertTree := (.branch false t204301 [(4,t204302),(8,t204303)])
theorem t192954_ok : checkTreeNode 12 85 14 [1,3,9,11,0,5,10,7,0,6,2] [] [] t192954 = true := by
  dsimp only [t192954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204301_ok,t204302_ok,t204303_ok]
  decide +kernel
def t192953 : CertTree := (.branch false t204298 [(3,t204299),(6,t204300)])
theorem t192953_ok : checkTreeNode 12 85 14 [1,3,9,0,10,5,0,7,11,6,2] [] [] t192953 = true := by
  dsimp only [t192953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204298_ok,t204299_ok,t204300_ok]
  decide +kernel
def t192952 : CertTree := (.branch false t204295 [(6,t204296),(8,t204297)])
theorem t192952_ok : checkTreeNode 12 85 14 [1,3,9,11,10,5,0,7,0,6,2] [] [] t192952 = true := by
  dsimp only [t192952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204295_ok,t204296_ok,t204297_ok]
  decide +kernel
def t192951 : CertTree := (.branch false t204292 [(6,t204293),(8,t204294)])
theorem t192951_ok : checkTreeNode 12 85 14 [1,3,9,10,11,5,0,7,0,6,2] [] [] t192951 = true := by
  dsimp only [t192951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204292_ok,t204293_ok,t204294_ok]
  decide +kernel
def t169695 : CertTree := (.branch false t192980 [(2,t192981),(4,t192982)])
theorem t169695_ok : checkTreeNode 12 85 13 [1,3,0,6,0,7,5,11,9,8,2] [] [] t169695 = true := by
  dsimp only [t169695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192980_ok,t192981_ok,t192982_ok]
  decide +kernel
def t169694 : CertTree := (.branch false t192977 [(2,t192978),(8,t192979)])
theorem t169694_ok : checkTreeNode 12 85 13 [1,3,0,6,11,7,5,9,0,8,2] [] [] t169694 = true := by
  dsimp only [t169694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192977_ok,t192978_ok,t192979_ok]
  decide +kernel
def t169693 : CertTree := (.branch false t192974 [(2,t192975),(4,t192976)])
theorem t169693_ok : checkTreeNode 12 85 13 [1,3,0,6,0,7,5,10,8,9,2] [] [] t169693 = true := by
  dsimp only [t169693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192974_ok,t192975_ok,t192976_ok]
  decide +kernel
def t169692 : CertTree := (.advance 6 8 t192973)
theorem t169692_ok : checkTreeNode 12 85 13 [1,3,0,6,0,7,5,8,10,9,2] [] [] t169692 = true := by
  dsimp only [t169692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192973_ok]
  decide +kernel
def t169691 : CertTree := (.advance 6 8 t192972)
theorem t169691_ok : checkTreeNode 12 85 13 [1,3,0,6,10,7,5,8,0,9,2] [] [] t169691 = true := by
  dsimp only [t169691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192972_ok]
  decide +kernel
def t169690 : CertTree := (.conflictDup 4 6 8 11)
theorem t169690_ok : checkTreeNode 12 85 13 [1,3,0,6,7,12,5,11,9,8,2] [] [] t169690 = true := by
  decide +kernel
def t169689 : CertTree := (.conflictDup 1 5 7 10)
theorem t169689_ok : checkTreeNode 12 85 13 [1,3,12,6,7,0,5,11,9,8,2] [] [] t169689 = true := by
  decide +kernel
def t169688 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169688_ok : checkTreeNode 12 85 13 [1,3,0,6,7,0,5,11,9,8,2] [12] [] t169688 = true := by
  decide +kernel
def t169687 : CertTree := (.conflictDup 6 8 8 10)
theorem t169687_ok : checkTreeNode 12 85 13 [1,3,0,6,7,11,5,12,9,8,2] [] [] t169687 = true := by
  decide +kernel
def t169686 : CertTree := (.conflictDup 0 3 5 7)
theorem t169686_ok : checkTreeNode 12 85 13 [1,3,12,6,7,11,5,0,9,8,2] [] [] t169686 = true := by
  decide +kernel
def t169685 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t169685_ok : checkTreeNode 12 85 13 [1,3,0,6,7,11,5,0,9,8,2] [12] [] t169685 = true := by
  decide +kernel
def t169684 : CertTree := (.conflictDup 4 6 8 10)
theorem t169684_ok : checkTreeNode 12 85 13 [1,3,0,6,7,12,5,9,11,8,2] [] [] t169684 = true := by
  decide +kernel
def t169683 : CertTree := (.conflictDup 1 4 8 11)
theorem t169683_ok : checkTreeNode 12 85 13 [1,3,12,6,7,0,5,9,11,8,2] [] [] t169683 = true := by
  decide +kernel
def t169682 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169682_ok : checkTreeNode 12 85 13 [1,3,0,6,7,0,5,9,11,8,2] [12] [] t169682 = true := by
  decide +kernel
def t169681 : CertTree := (.conflictDup 3 7 7 10)
theorem t169681_ok : checkTreeNode 12 85 13 [1,3,0,6,7,11,5,9,12,8,2] [] [] t169681 = true := by
  decide +kernel
def t169680 : CertTree := (.conflictDup 2 5 5 8)
theorem t169680_ok : checkTreeNode 12 85 13 [1,3,12,6,7,11,5,9,0,8,2] [] [] t169680 = true := by
  decide +kernel
def t169679 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169679_ok : checkTreeNode 12 85 13 [1,3,0,6,7,11,5,9,0,8,2] [12] [] t169679 = true := by
  decide +kernel
def t169678 : CertTree := (.conflictDup 4 6 8 11)
theorem t169678_ok : checkTreeNode 12 85 13 [1,3,0,6,7,12,5,10,8,9,2] [] [] t169678 = true := by
  decide +kernel
def t169677 : CertTree := (.conflictDup 0 5 7 11)
theorem t169677_ok : checkTreeNode 12 85 13 [1,3,12,6,7,0,5,10,8,9,2] [] [] t169677 = true := by
  decide +kernel
def t169676 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169676_ok : checkTreeNode 12 85 13 [1,3,0,6,7,0,5,10,8,9,2] [12] [] t169676 = true := by
  decide +kernel
def t169647 : CertTree := (.conflictDup 3 5 7 10)
theorem t169647_ok : checkTreeNode 12 85 13 [1,3,0,11,12,5,9,10,7,6,2] [] [] t169647 = true := by
  decide +kernel
def t169646 : CertTree := (.conflictDup 1 3 8 11)
theorem t169646_ok : checkTreeNode 12 85 13 [1,3,12,11,0,5,9,10,7,6,2] [] [] t169646 = true := by
  decide +kernel
def t169645 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t169645_ok : checkTreeNode 12 85 13 [1,3,0,11,0,5,9,10,7,6,2] [12] [] t169645 = true := by
  decide +kernel
def t169644 : CertTree := (.conflictDup 4 7 7 11)
theorem t169644_ok : checkTreeNode 12 85 13 [1,3,0,10,12,5,9,11,7,6,2] [] [] t169644 = true := by
  decide +kernel
def t169643 : CertTree := (.conflictDup 1 3 8 11)
theorem t169643_ok : checkTreeNode 12 85 13 [1,3,12,10,0,5,9,11,7,6,2] [] [] t169643 = true := by
  decide +kernel
def t169642 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t169642_ok : checkTreeNode 12 85 13 [1,3,0,10,0,5,9,11,7,6,2] [12] [] t169642 = true := by
  decide +kernel
def t169641 : CertTree := (.conflictDup 4 7 7 10)
theorem t169641_ok : checkTreeNode 12 85 13 [1,3,0,10,11,5,9,12,7,6,2] [] [] t169641 = true := by
  decide +kernel
def t169640 : CertTree := (.conflictDup 1 3 8 11)
theorem t169640_ok : checkTreeNode 12 85 13 [1,3,12,10,11,5,9,0,7,6,2] [] [] t169640 = true := by
  decide +kernel
def t169639 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t169639_ok : checkTreeNode 12 85 13 [1,3,0,10,11,5,9,0,7,6,2] [12] [] t169639 = true := by
  decide +kernel
def t169638 : CertTree := (.conflictDup 4 7 7 10)
theorem t169638_ok : checkTreeNode 12 85 13 [1,3,0,10,9,5,11,12,7,6,2] [] [] t169638 = true := by
  decide +kernel
def t169637 : CertTree := (.conflictDup 1 3 8 11)
theorem t169637_ok : checkTreeNode 12 85 13 [1,3,12,10,9,5,11,0,7,6,2] [] [] t169637 = true := by
  decide +kernel
def t169636 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t169636_ok : checkTreeNode 12 85 13 [1,3,0,10,9,5,11,0,7,6,2] [12] [] t169636 = true := by
  decide +kernel
def t169635 : CertTree := (.conflictDup 4 6 7 9)
theorem t169635_ok : checkTreeNode 12 85 13 [1,3,0,9,12,5,11,10,7,6,2] [] [] t169635 = true := by
  decide +kernel
def t169634 : CertTree := (.conflictDup 1 3 8 11)
theorem t169634_ok : checkTreeNode 12 85 13 [1,3,12,9,0,5,11,10,7,6,2] [] [] t169634 = true := by
  decide +kernel
def t169633 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t169633_ok : checkTreeNode 12 85 13 [1,3,0,9,0,5,11,10,7,6,2] [12] [] t169633 = true := by
  decide +kernel
def t169632 : CertTree := (.conflictDup 4 6 8 10)
theorem t169632_ok : checkTreeNode 12 85 13 [1,3,0,10,12,5,9,7,11,6,2] [] [] t169632 = true := by
  decide +kernel
def t169631 : CertTree := (.conflictDup 0 4 7 11)
theorem t169631_ok : checkTreeNode 12 85 13 [1,3,12,10,0,5,9,7,11,6,2] [] [] t169631 = true := by
  decide +kernel
def t169630 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t169630_ok : checkTreeNode 12 85 13 [1,3,0,10,0,5,9,7,11,6,2] [12] [] t169630 = true := by
  decide +kernel
def t169629 : CertTree := (.conflictDup 3 5 8 11)
theorem t169629_ok : checkTreeNode 12 85 13 [1,3,0,11,9,5,10,7,12,6,2] [] [] t169629 = true := by
  decide +kernel
def t169628 : CertTree := (.conflictDup 1 3 5 7)
theorem t169628_ok : checkTreeNode 12 85 13 [1,3,12,11,9,5,10,7,0,6,2] [] [] t169628 = true := by
  decide +kernel
def t169627 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169627_ok : checkTreeNode 12 85 13 [1,3,0,11,9,5,10,7,0,6,2] [12] [] t169627 = true := by
  decide +kernel
def t169626 : CertTree := (.conflictDup 6 8 8 10)
theorem t169626_ok : checkTreeNode 12 85 13 [1,3,0,10,9,5,11,7,12,6,2] [] [] t169626 = true := by
  decide +kernel
def t169625 : CertTree := (.conflictDup 0 3 5 7)
theorem t169625_ok : checkTreeNode 12 85 13 [1,3,12,10,9,5,11,7,0,6,2] [] [] t169625 = true := by
  decide +kernel
def t169624 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169624_ok : checkTreeNode 12 85 13 [1,3,0,10,9,5,11,7,0,6,2] [12] [] t169624 = true := by
  decide +kernel
def t169623 : CertTree := (.conflictDup 3 5 8 11)
theorem t169623_ok : checkTreeNode 12 85 13 [1,3,0,9,11,5,10,7,12,6,2] [] [] t169623 = true := by
  decide +kernel
def t169622 : CertTree := (.conflictDup 1 3 5 7)
theorem t169622_ok : checkTreeNode 12 85 13 [1,3,12,9,11,5,10,7,0,6,2] [] [] t169622 = true := by
  decide +kernel
def t169621 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169621_ok : checkTreeNode 12 85 13 [1,3,0,9,11,5,10,7,0,6,2] [12] [] t169621 = true := by
  decide +kernel
def t169620 : CertTree := (.conflictDup 6 8 8 10)
theorem t169620_ok : checkTreeNode 12 85 13 [1,3,0,9,10,5,11,7,12,6,2] [] [] t169620 = true := by
  decide +kernel
def t169619 : CertTree := (.conflictDup 0 3 5 7)
theorem t169619_ok : checkTreeNode 12 85 13 [1,3,12,9,10,5,11,7,0,6,2] [] [] t169619 = true := by
  decide +kernel
def t169618 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169618_ok : checkTreeNode 12 85 13 [1,3,0,9,10,5,11,7,0,6,2] [12] [] t169618 = true := by
  decide +kernel
def t169617 : CertTree := (.conflictDup 3 5 8 11)
theorem t169617_ok : checkTreeNode 12 85 13 [1,3,10,9,11,5,0,7,12,6,2] [] [] t169617 = true := by
  decide +kernel
def t169616 : CertTree := (.conflictDup 2 4 6 8)
theorem t169616_ok : checkTreeNode 12 85 13 [1,3,10,9,11,5,12,7,0,6,2] [] [] t169616 = true := by
  decide +kernel
def t169615 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t169615_ok : checkTreeNode 12 85 13 [1,3,10,9,11,5,0,7,0,6,2] [12] [] t169615 = true := by
  decide +kernel
def t169614 : CertTree := (.advance 0 3 t192954)
theorem t169614_ok : checkTreeNode 12 85 13 [1,3,9,11,0,5,10,7,0,6,2] [] [] t169614 = true := by
  dsimp only [t169614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192954_ok]
  decide +kernel
def t169613 : CertTree := (.advance 0 3 t192953)
theorem t169613_ok : checkTreeNode 12 85 13 [1,3,9,0,10,5,0,7,11,6,2] [] [] t169613 = true := by
  dsimp only [t169613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192953_ok]
  decide +kernel
def t169612 : CertTree := (.advance 0 3 t192952)
theorem t169612_ok : checkTreeNode 12 85 13 [1,3,9,11,10,5,0,7,0,6,2] [] [] t169612 = true := by
  dsimp only [t169612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192952_ok]
  decide +kernel
def t169611 : CertTree := (.advance 0 3 t192951)
theorem t169611_ok : checkTreeNode 12 85 13 [1,3,9,10,11,5,0,7,0,6,2] [] [] t169611 = true := by
  dsimp only [t169611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192951_ok]
  decide +kernel
def t134488 : CertTree := (.advance 5 7 t169695)
theorem t134488_ok : checkTreeNode 12 85 12 [1,3,0,6,0,7,5,11,9,8,2] [] [] t134488 = true := by
  dsimp only [t134488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169695_ok]
  decide +kernel
def t134487 : CertTree := (.conflictDup 3 5 8 10)
theorem t134487_ok : checkTreeNode 12 85 12 [1,3,0,6,11,7,5,0,9,8,2] [] [] t134487 = true := by
  decide +kernel
def t134486 : CertTree := (.conflictDup 2 4 8 10)
theorem t134486_ok : checkTreeNode 12 85 12 [1,3,11,6,0,7,5,0,9,8,2] [] [] t134486 = true := by
  decide +kernel
def t134485 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t134485_ok : checkTreeNode 12 85 12 [1,3,0,6,0,7,5,0,9,8,2] [11] [] t134485 = true := by
  decide +kernel
def t134484 : CertTree := (.conflictDup 5 8 8 11)
theorem t134484_ok : checkTreeNode 12 85 12 [1,3,0,6,0,7,5,9,11,8,2] [] [] t134484 = true := by
  decide +kernel
def t134483 : CertTree := (.advance 5 7 t169694)
theorem t134483_ok : checkTreeNode 12 85 12 [1,3,0,6,11,7,5,9,0,8,2] [] [] t134483 = true := by
  dsimp only [t134483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169694_ok]
  decide +kernel
def t134482 : CertTree := (.conflictDup 1 3 6 8)
theorem t134482_ok : checkTreeNode 12 85 12 [1,3,11,6,0,7,5,9,0,8,2] [] [] t134482 = true := by
  decide +kernel
def t134481 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t134481_ok : checkTreeNode 12 85 12 [1,3,0,6,0,7,5,9,0,8,2] [11] [] t134481 = true := by
  decide +kernel
def t134480 : CertTree := (.conflictDup 4 7 8 11)
theorem t134480_ok : checkTreeNode 12 85 12 [1,3,0,6,9,7,5,0,11,8,2] [] [] t134480 = true := by
  decide +kernel
def t134479 : CertTree := (.conflictDup 4 6 6 8)
theorem t134479_ok : checkTreeNode 12 85 12 [1,3,0,6,9,7,5,11,0,8,2] [] [] t134479 = true := by
  decide +kernel
def t134478 : CertTree := (.conflictDup 0 4 4 7)
theorem t134478_ok : checkTreeNode 12 85 12 [1,3,11,6,9,7,5,0,0,8,2] [] [] t134478 = true := by
  decide +kernel
def t134477 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t134477_ok : checkTreeNode 12 85 12 [1,3,0,6,9,7,5,0,0,8,2] [11] [] t134477 = true := by
  decide +kernel
def t134476 : CertTree := (.advance 5 7 t169693)
theorem t134476_ok : checkTreeNode 12 85 12 [1,3,0,6,0,7,5,10,8,9,2] [] [] t134476 = true := by
  dsimp only [t134476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169693_ok]
  decide +kernel
def t134475 : CertTree := (.advance 5 7 t169692)
theorem t134475_ok : checkTreeNode 12 85 12 [1,3,0,6,0,7,5,8,10,9,2] [] [] t134475 = true := by
  dsimp only [t134475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169692_ok]
  decide +kernel
def t134474 : CertTree := (.advance 5 7 t169691)
theorem t134474_ok : checkTreeNode 12 85 12 [1,3,0,6,10,7,5,8,0,9,2] [] [] t134474 = true := by
  dsimp only [t134474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169691_ok]
  decide +kernel
def t134473 : CertTree := (.branch false t169688 [(2,t169689),(5,t169690)])
theorem t134473_ok : checkTreeNode 12 85 12 [1,3,0,6,7,0,5,11,9,8,2] [] [] t134473 = true := by
  dsimp only [t134473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169688_ok,t169689_ok,t169690_ok]
  decide +kernel
def t134472 : CertTree := (.branch false t169685 [(2,t169686),(7,t169687)])
theorem t134472_ok : checkTreeNode 12 85 12 [1,3,0,6,7,11,5,0,9,8,2] [] [] t134472 = true := by
  dsimp only [t134472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169685_ok,t169686_ok,t169687_ok]
  decide +kernel
def t134471 : CertTree := (.conflictDup 2 4 8 10)
theorem t134471_ok : checkTreeNode 12 85 12 [1,3,11,6,7,0,5,0,9,8,2] [] [] t134471 = true := by
  decide +kernel
def t134470 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t134470_ok : checkTreeNode 12 85 12 [1,3,0,6,7,0,5,0,9,8,2] [11] [] t134470 = true := by
  decide +kernel
def t134469 : CertTree := (.branch false t169682 [(2,t169683),(5,t169684)])
theorem t134469_ok : checkTreeNode 12 85 12 [1,3,0,6,7,0,5,9,11,8,2] [] [] t134469 = true := by
  dsimp only [t134469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169682_ok,t169683_ok,t169684_ok]
  decide +kernel
def t134468 : CertTree := (.branch false t169679 [(2,t169680),(8,t169681)])
theorem t134468_ok : checkTreeNode 12 85 12 [1,3,0,6,7,11,5,9,0,8,2] [] [] t134468 = true := by
  dsimp only [t134468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169679_ok,t169680_ok,t169681_ok]
  decide +kernel
def t134467 : CertTree := (.conflictDup 1 3 6 8)
theorem t134467_ok : checkTreeNode 12 85 12 [1,3,11,6,7,0,5,9,0,8,2] [] [] t134467 = true := by
  decide +kernel
def t134466 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t134466_ok : checkTreeNode 12 85 12 [1,3,0,6,7,0,5,9,0,8,2] [11] [] t134466 = true := by
  decide +kernel
def t134465 : CertTree := (.conflictDup 4 7 8 11)
theorem t134465_ok : checkTreeNode 12 85 12 [1,3,0,6,7,9,5,0,11,8,2] [] [] t134465 = true := by
  decide +kernel
def t134464 : CertTree := (.conflictDup 4 6 6 8)
theorem t134464_ok : checkTreeNode 12 85 12 [1,3,0,6,7,9,5,11,0,8,2] [] [] t134464 = true := by
  decide +kernel
def t134463 : CertTree := (.conflictDup 1 3 5 7)
theorem t134463_ok : checkTreeNode 12 85 12 [1,3,11,6,7,9,5,0,0,8,2] [] [] t134463 = true := by
  decide +kernel
def t134462 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t134462_ok : checkTreeNode 12 85 12 [1,3,0,6,7,9,5,0,0,8,2] [11] [] t134462 = true := by
  decide +kernel
def t134461 : CertTree := (.branch false t169676 [(2,t169677),(5,t169678)])
theorem t134461_ok : checkTreeNode 12 85 12 [1,3,0,6,7,0,5,10,8,9,2] [] [] t134461 = true := by
  dsimp only [t134461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169676_ok,t169677_ok,t169678_ok]
  decide +kernel
def t134460 : CertTree := (.conflictDup 4 6 8 10)
theorem t134460_ok : checkTreeNode 12 85 12 [1,3,0,6,7,11,5,9,8,10,2] [] [] t134460 = true := by
  decide +kernel
def t134459 : CertTree := (.conflictDup 1 4 8 11)
theorem t134459_ok : checkTreeNode 12 85 12 [1,3,11,6,7,0,5,9,8,10,2] [] [] t134459 = true := by
  decide +kernel
def t134458 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t134458_ok : checkTreeNode 12 85 12 [1,3,0,6,7,0,5,9,8,10,2] [11] [] t134458 = true := by
  decide +kernel
def t134457 : CertTree := (.conflictDup 4 6 6 8)
theorem t134457_ok : checkTreeNode 12 85 12 [1,3,0,6,7,9,5,11,8,10,2] [] [] t134457 = true := by
  decide +kernel
def t134456 : CertTree := (.conflictDup 1 4 8 11)
theorem t134456_ok : checkTreeNode 12 85 12 [1,3,11,6,7,9,5,0,8,10,2] [] [] t134456 = true := by
  decide +kernel
def t134455 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t134455_ok : checkTreeNode 12 85 12 [1,3,0,6,7,9,5,0,8,10,2] [11] [] t134455 = true := by
  decide +kernel
def t134439 : CertTree := (.conflictDup 5 7 7 9)
theorem t134439_ok : checkTreeNode 12 85 12 [1,3,0,10,0,5,11,9,7,6,2] [] [] t134439 = true := by
  decide +kernel
def t134438 : CertTree := (.conflictDup 4 6 7 9)
theorem t134438_ok : checkTreeNode 12 85 12 [1,3,0,10,11,5,0,9,7,6,2] [] [] t134438 = true := by
  decide +kernel
def t134437 : CertTree := (.conflictDup 0 3 8 11)
theorem t134437_ok : checkTreeNode 12 85 12 [1,3,11,10,0,5,0,9,7,6,2] [] [] t134437 = true := by
  decide +kernel
def t134436 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t134436_ok : checkTreeNode 12 85 12 [1,3,0,10,0,5,0,9,7,6,2] [11] [] t134436 = true := by
  decide +kernel
def t134435 : CertTree := (.conflictDup 4 7 7 11)
theorem t134435_ok : checkTreeNode 12 85 12 [1,3,0,0,11,5,9,10,7,6,2] [] [] t134435 = true := by
  decide +kernel
def t134434 : CertTree := (.branch false t169645 [(2,t169646),(4,t169647)])
theorem t134434_ok : checkTreeNode 12 85 12 [1,3,0,11,0,5,9,10,7,6,2] [] [] t134434 = true := by
  dsimp only [t134434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169645_ok,t169646_ok,t169647_ok]
  decide +kernel
def t134433 : CertTree := (.conflictDup 0 3 8 11)
theorem t134433_ok : checkTreeNode 12 85 12 [1,3,11,0,0,5,9,10,7,6,2] [] [] t134433 = true := by
  decide +kernel
def t134432 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t134432_ok : checkTreeNode 12 85 12 [1,3,0,0,0,5,9,10,7,6,2] [11] [] t134432 = true := by
  decide +kernel
def t134431 : CertTree := (.branch false t169642 [(2,t169643),(4,t169644)])
theorem t134431_ok : checkTreeNode 12 85 12 [1,3,0,10,0,5,9,11,7,6,2] [] [] t134431 = true := by
  dsimp only [t134431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169642_ok,t169643_ok,t169644_ok]
  decide +kernel
def t134430 : CertTree := (.branch false t169639 [(2,t169640),(7,t169641)])
theorem t134430_ok : checkTreeNode 12 85 12 [1,3,0,10,11,5,9,0,7,6,2] [] [] t134430 = true := by
  dsimp only [t134430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169639_ok,t169640_ok,t169641_ok]
  decide +kernel
def t134429 : CertTree := (.conflictDup 0 3 8 11)
theorem t134429_ok : checkTreeNode 12 85 12 [1,3,11,10,0,5,9,0,7,6,2] [] [] t134429 = true := by
  decide +kernel
def t134428 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t134428_ok : checkTreeNode 12 85 12 [1,3,0,10,0,5,9,0,7,6,2] [11] [] t134428 = true := by
  decide +kernel
def t134427 : CertTree := (.conflictDup 4 7 7 11)
theorem t134427_ok : checkTreeNode 12 85 12 [1,3,0,0,9,5,11,10,7,6,2] [] [] t134427 = true := by
  decide +kernel
def t134426 : CertTree := (.conflictDup 3 6 7 11)
theorem t134426_ok : checkTreeNode 12 85 12 [1,3,0,11,9,5,0,10,7,6,2] [] [] t134426 = true := by
  decide +kernel
def t134425 : CertTree := (.conflictDup 0 3 8 11)
theorem t134425_ok : checkTreeNode 12 85 12 [1,3,11,0,9,5,0,10,7,6,2] [] [] t134425 = true := by
  decide +kernel
def t134424 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t134424_ok : checkTreeNode 12 85 12 [1,3,0,0,9,5,0,10,7,6,2] [11] [] t134424 = true := by
  decide +kernel
def t134423 : CertTree := (.conflictDup 3 6 7 10)
theorem t134423_ok : checkTreeNode 12 85 12 [1,3,0,10,9,5,0,11,7,6,2] [] [] t134423 = true := by
  decide +kernel
def t134422 : CertTree := (.branch false t169636 [(2,t169637),(7,t169638)])
theorem t134422_ok : checkTreeNode 12 85 12 [1,3,0,10,9,5,11,0,7,6,2] [] [] t134422 = true := by
  dsimp only [t134422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169636_ok,t169637_ok,t169638_ok]
  decide +kernel
def t134421 : CertTree := (.conflictDup 0 3 8 11)
theorem t134421_ok : checkTreeNode 12 85 12 [1,3,11,10,9,5,0,0,7,6,2] [] [] t134421 = true := by
  decide +kernel
def t134420 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t134420_ok : checkTreeNode 12 85 12 [1,3,0,10,9,5,0,0,7,6,2] [11] [] t134420 = true := by
  decide +kernel
def t134419 : CertTree := (.branch false t169633 [(2,t169634),(4,t169635)])
theorem t134419_ok : checkTreeNode 12 85 12 [1,3,0,9,0,5,11,10,7,6,2] [] [] t134419 = true := by
  dsimp only [t134419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169633_ok,t169634_ok,t169635_ok]
  decide +kernel
def t134418 : CertTree := (.conflictDup 3 6 7 11)
theorem t134418_ok : checkTreeNode 12 85 12 [1,3,0,9,11,5,0,10,7,6,2] [] [] t134418 = true := by
  decide +kernel
def t134417 : CertTree := (.conflictDup 0 3 8 11)
theorem t134417_ok : checkTreeNode 12 85 12 [1,3,11,9,0,5,0,10,7,6,2] [] [] t134417 = true := by
  decide +kernel
def t134416 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t134416_ok : checkTreeNode 12 85 12 [1,3,0,9,0,5,0,10,7,6,2] [11] [] t134416 = true := by
  decide +kernel
def t134415 : CertTree := (.conflictDup 5 7 7 9)
theorem t134415_ok : checkTreeNode 12 85 12 [1,3,0,10,0,5,11,7,9,6,2] [] [] t134415 = true := by
  decide +kernel
def t134414 : CertTree := (.conflictDup 4 6 7 9)
theorem t134414_ok : checkTreeNode 12 85 12 [1,3,0,10,11,5,0,7,9,6,2] [] [] t134414 = true := by
  decide +kernel
def t134413 : CertTree := (.conflictDup 0 3 8 10)
theorem t134413_ok : checkTreeNode 12 85 12 [1,3,11,10,0,5,0,7,9,6,2] [] [] t134413 = true := by
  decide +kernel
def t134412 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t134412_ok : checkTreeNode 12 85 12 [1,3,0,10,0,5,0,7,9,6,2] [11] [] t134412 = true := by
  decide +kernel
def t134411 : CertTree := (.conflictDup 4 7 7 10)
theorem t134411_ok : checkTreeNode 12 85 12 [1,3,0,0,10,5,9,7,11,6,2] [] [] t134411 = true := by
  decide +kernel
def t134410 : CertTree := (.conflictDup 3 5 5 8)
theorem t134410_ok : checkTreeNode 12 85 12 [1,3,0,11,10,5,9,7,0,6,2] [] [] t134410 = true := by
  decide +kernel
def t134409 : CertTree := (.conflictDup 1 3 5 7)
theorem t134409_ok : checkTreeNode 12 85 12 [1,3,11,0,10,5,9,7,0,6,2] [] [] t134409 = true := by
  decide +kernel
def t134408 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t134408_ok : checkTreeNode 12 85 12 [1,3,0,0,10,5,9,7,0,6,2] [11] [] t134408 = true := by
  decide +kernel
def t134407 : CertTree := (.branch false t169630 [(2,t169631),(4,t169632)])
theorem t134407_ok : checkTreeNode 12 85 12 [1,3,0,10,0,5,9,7,11,6,2] [] [] t134407 = true := by
  dsimp only [t134407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169630_ok,t169631_ok,t169632_ok]
  decide +kernel
def t134406 : CertTree := (.conflictDup 4 6 6 8)
theorem t134406_ok : checkTreeNode 12 85 12 [1,3,0,10,11,5,9,7,0,6,2] [] [] t134406 = true := by
  decide +kernel
def t134405 : CertTree := (.conflictDup 2 4 5 8)
theorem t134405_ok : checkTreeNode 12 85 12 [1,3,11,10,0,5,9,7,0,6,2] [] [] t134405 = true := by
  decide +kernel
def t134404 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t134404_ok : checkTreeNode 12 85 12 [1,3,0,10,0,5,9,7,0,6,2] [11] [] t134404 = true := by
  decide +kernel
def t134403 : CertTree := (.conflictDup 6 8 8 11)
theorem t134403_ok : checkTreeNode 12 85 12 [1,3,0,0,9,5,11,7,10,6,2] [] [] t134403 = true := by
  decide +kernel
def t134402 : CertTree := (.conflictDup 3 6 7 11)
theorem t134402_ok : checkTreeNode 12 85 12 [1,3,0,11,9,5,0,7,10,6,2] [] [] t134402 = true := by
  decide +kernel
def t134401 : CertTree := (.conflictDup 1 3 4 6)
theorem t134401_ok : checkTreeNode 12 85 12 [1,3,11,0,9,5,0,7,10,6,2] [] [] t134401 = true := by
  decide +kernel
def t134400 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t134400_ok : checkTreeNode 12 85 12 [1,3,0,0,9,5,0,7,10,6,2] [11] [] t134400 = true := by
  decide +kernel
def t134399 : CertTree := (.conflictDup 6 8 8 10)
theorem t134399_ok : checkTreeNode 12 85 12 [1,3,0,0,9,5,10,7,11,6,2] [] [] t134399 = true := by
  decide +kernel
def t134398 : CertTree := (.branch false t169627 [(2,t169628),(8,t169629)])
theorem t134398_ok : checkTreeNode 12 85 12 [1,3,0,11,9,5,10,7,0,6,2] [] [] t134398 = true := by
  dsimp only [t134398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169627_ok,t169628_ok,t169629_ok]
  decide +kernel
def t134397 : CertTree := (.conflictDup 0 3 5 7)
theorem t134397_ok : checkTreeNode 12 85 12 [1,3,11,0,9,5,10,7,0,6,2] [] [] t134397 = true := by
  decide +kernel
def t134396 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t134396_ok : checkTreeNode 12 85 12 [1,3,0,0,9,5,10,7,0,6,2] [11] [] t134396 = true := by
  decide +kernel
def t134395 : CertTree := (.conflictDup 3 5 8 11)
theorem t134395_ok : checkTreeNode 12 85 12 [1,3,0,10,9,5,0,7,11,6,2] [] [] t134395 = true := by
  decide +kernel
def t134394 : CertTree := (.branch false t169624 [(2,t169625),(8,t169626)])
theorem t134394_ok : checkTreeNode 12 85 12 [1,3,0,10,9,5,11,7,0,6,2] [] [] t134394 = true := by
  dsimp only [t134394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169624_ok,t169625_ok,t169626_ok]
  decide +kernel
def t134393 : CertTree := (.conflictDup 1 3 4 6)
theorem t134393_ok : checkTreeNode 12 85 12 [1,3,11,10,9,5,0,7,0,6,2] [] [] t134393 = true := by
  decide +kernel
def t134392 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t134392_ok : checkTreeNode 12 85 12 [1,3,0,10,9,5,0,7,0,6,2] [11] [] t134392 = true := by
  decide +kernel
def t134391 : CertTree := (.conflictDup 6 8 8 11)
theorem t134391_ok : checkTreeNode 12 85 12 [1,3,0,9,0,5,11,7,10,6,2] [] [] t134391 = true := by
  decide +kernel
def t134390 : CertTree := (.conflictDup 4 6 8 10)
theorem t134390_ok : checkTreeNode 12 85 12 [1,3,0,9,11,5,0,7,10,6,2] [] [] t134390 = true := by
  decide +kernel
def t134389 : CertTree := (.conflictDup 1 4 7 10)
theorem t134389_ok : checkTreeNode 12 85 12 [1,3,11,9,0,5,0,7,10,6,2] [] [] t134389 = true := by
  decide +kernel
def t134388 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t134388_ok : checkTreeNode 12 85 12 [1,3,0,9,0,5,0,7,10,6,2] [11] [] t134388 = true := by
  decide +kernel
def t134387 : CertTree := (.conflictDup 6 8 8 10)
theorem t134387_ok : checkTreeNode 12 85 12 [1,3,0,9,0,5,10,7,11,6,2] [] [] t134387 = true := by
  decide +kernel
def t134386 : CertTree := (.branch false t169621 [(2,t169622),(8,t169623)])
theorem t134386_ok : checkTreeNode 12 85 12 [1,3,0,9,11,5,10,7,0,6,2] [] [] t134386 = true := by
  dsimp only [t134386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169621_ok,t169622_ok,t169623_ok]
  decide +kernel
def t134385 : CertTree := (.conflictDup 0 3 5 7)
theorem t134385_ok : checkTreeNode 12 85 12 [1,3,11,9,0,5,10,7,0,6,2] [] [] t134385 = true := by
  decide +kernel
def t134384 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t134384_ok : checkTreeNode 12 85 12 [1,3,0,9,0,5,10,7,0,6,2] [11] [] t134384 = true := by
  decide +kernel
def t134383 : CertTree := (.conflictDup 3 5 8 11)
theorem t134383_ok : checkTreeNode 12 85 12 [1,3,0,9,10,5,0,7,11,6,2] [] [] t134383 = true := by
  decide +kernel
def t134382 : CertTree := (.branch false t169618 [(2,t169619),(8,t169620)])
theorem t134382_ok : checkTreeNode 12 85 12 [1,3,0,9,10,5,11,7,0,6,2] [] [] t134382 = true := by
  dsimp only [t134382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169618_ok,t169619_ok,t169620_ok]
  decide +kernel
def t134381 : CertTree := (.conflictDup 0 3 4 6)
theorem t134381_ok : checkTreeNode 12 85 12 [1,3,11,9,10,5,0,7,0,6,2] [] [] t134381 = true := by
  decide +kernel
def t134380 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t134380_ok : checkTreeNode 12 85 12 [1,3,0,9,10,5,0,7,0,6,2] [11] [] t134380 = true := by
  decide +kernel
def t134379 : CertTree := (.conflictDup 2 4 8 11)
theorem t134379_ok : checkTreeNode 12 85 12 [1,3,10,9,0,5,0,7,11,6,2] [] [] t134379 = true := by
  decide +kernel
def t134378 : CertTree := (.conflictDup 0 4 5 8)
theorem t134378_ok : checkTreeNode 12 85 12 [1,3,10,9,0,5,11,7,0,6,2] [] [] t134378 = true := by
  decide +kernel
def t134377 : CertTree := (.branch false t169615 [(6,t169616),(8,t169617)])
theorem t134377_ok : checkTreeNode 12 85 12 [1,3,10,9,11,5,0,7,0,6,2] [] [] t134377 = true := by
  dsimp only [t134377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169615_ok,t169616_ok,t169617_ok]
  decide +kernel
def t134376 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t134376_ok : checkTreeNode 12 85 12 [1,3,10,9,0,5,0,7,0,6,2] [11] [] t134376 = true := by
  decide +kernel
def t134375 : CertTree := (.conflictDup 6 8 8 11)
theorem t134375_ok : checkTreeNode 12 85 12 [1,3,9,0,0,5,11,7,10,6,2] [] [] t134375 = true := by
  decide +kernel
def t134374 : CertTree := (.conflictDup 4 6 8 10)
theorem t134374_ok : checkTreeNode 12 85 12 [1,3,9,0,11,5,0,7,10,6,2] [] [] t134374 = true := by
  decide +kernel
def t134373 : CertTree := (.conflictDup 1 4 7 10)
theorem t134373_ok : checkTreeNode 12 85 12 [1,3,9,11,0,5,0,7,10,6,2] [] [] t134373 = true := by
  decide +kernel
def t134372 : CertTree := (.dual 48 [(2,p 0x1724e62278c41852082902),(1,p 0x1320e61e68a41842082102),(2,p 0x1120e61e68841842082102),(3,p 0x111ce61a2908),(1,p 0x1ce7162108)] [])
theorem t134372_ok : checkTreeNode 12 85 12 [1,3,9,0,0,5,0,7,10,6,2] [11] [] t134372 = true := by
  decide +kernel
def t134371 : CertTree := (.conflictDup 6 8 8 10)
theorem t134371_ok : checkTreeNode 12 85 12 [1,3,9,0,0,5,10,7,11,6,2] [] [] t134371 = true := by
  decide +kernel
def t134370 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t134370_ok : checkTreeNode 12 85 12 [1,3,9,0,11,5,10,7,0,6,2] [] [] t134370 = true := by
  decide +kernel
def t134369 : CertTree := (.advance 1 3 t169614)
theorem t134369_ok : checkTreeNode 12 85 12 [1,3,9,11,0,5,10,7,0,6,2] [] [] t134369 = true := by
  dsimp only [t134369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169614_ok]
  decide +kernel
def t134368 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t134368_ok : checkTreeNode 12 85 12 [1,3,9,0,0,5,10,7,0,6,2] [11] [] t134368 = true := by
  decide +kernel
def t134367 : CertTree := (.advance 1 3 t169613)
theorem t134367_ok : checkTreeNode 12 85 12 [1,3,9,0,10,5,0,7,11,6,2] [] [] t134367 = true := by
  dsimp only [t134367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169613_ok]
  decide +kernel
def t134366 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t134366_ok : checkTreeNode 12 85 12 [1,3,9,0,10,5,11,7,0,6,2] [] [] t134366 = true := by
  decide +kernel
def t134365 : CertTree := (.advance 1 3 t169612)
theorem t134365_ok : checkTreeNode 12 85 12 [1,3,9,11,10,5,0,7,0,6,2] [] [] t134365 = true := by
  dsimp only [t134365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169612_ok]
  decide +kernel
def t134364 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t134364_ok : checkTreeNode 12 85 12 [1,3,9,0,10,5,0,7,0,6,2] [11] [] t134364 = true := by
  decide +kernel
def t134363 : CertTree := (.conflictDup 2 4 8 11)
theorem t134363_ok : checkTreeNode 12 85 12 [1,3,9,10,0,5,0,7,11,6,2] [] [] t134363 = true := by
  decide +kernel
def t134362 : CertTree := (.conflictDup 0 4 5 8)
theorem t134362_ok : checkTreeNode 12 85 12 [1,3,9,10,0,5,11,7,0,6,2] [] [] t134362 = true := by
  decide +kernel
def t134361 : CertTree := (.advance 1 3 t169611)
theorem t134361_ok : checkTreeNode 12 85 12 [1,3,9,10,11,5,0,7,0,6,2] [] [] t134361 = true := by
  dsimp only [t134361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169611_ok]
  decide +kernel
def t134360 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t134360_ok : checkTreeNode 12 85 12 [1,3,9,10,0,5,0,7,0,6,2] [11] [] t134360 = true := by
  decide +kernel
def t96209 : CertTree := (.branch false t134485 [(2,t134486),(4,t134487),(7,t134488)])
theorem t96209_ok : checkTreeNode 12 85 11 [1,3,0,6,0,7,5,0,9,8,2] [] [] t96209 = true := by
  dsimp only [t96209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134485_ok,t134486_ok,t134487_ok,t134488_ok]
  decide +kernel
def t96208 : CertTree := (.branch false t134481 [(2,t134482),(4,t134483),(8,t134484)])
theorem t96208_ok : checkTreeNode 12 85 11 [1,3,0,6,0,7,5,9,0,8,2] [] [] t96208 = true := by
  dsimp only [t96208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134481_ok,t134482_ok,t134483_ok,t134484_ok]
  decide +kernel
def t96207 : CertTree := (.branch false t134477 [(2,t134478),(7,t134479),(8,t134480)])
theorem t96207_ok : checkTreeNode 12 85 11 [1,3,0,6,9,7,5,0,0,8,2] [] [] t96207 = true := by
  dsimp only [t96207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134477_ok,t134478_ok,t134479_ok,t134480_ok]
  decide +kernel
def t96206 : CertTree := (.advance 9 11 t134476)
theorem t96206_ok : checkTreeNode 12 85 11 [1,3,0,6,0,7,5,10,8,9,2] [] [] t96206 = true := by
  dsimp only [t96206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134476_ok]
  decide +kernel
def t96205 : CertTree := (.conflictDup 4 6 8 10)
theorem t96205_ok : checkTreeNode 12 85 11 [1,3,0,6,10,7,5,0,8,9,2] [] [] t96205 = true := by
  decide +kernel
def t96204 : CertTree := (.conflictDup 1 4 8 11)
theorem t96204_ok : checkTreeNode 12 85 11 [1,3,10,6,0,7,5,0,8,9,2] [] [] t96204 = true := by
  decide +kernel
def t96203 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t96203_ok : checkTreeNode 12 85 11 [1,3,0,6,0,7,5,0,8,9,2] [10] [] t96203 = true := by
  decide +kernel
def t96202 : CertTree := (.conflictDup 5 7 9 11)
theorem t96202_ok : checkTreeNode 12 85 11 [1,3,0,6,0,7,5,9,8,10,2] [] [] t96202 = true := by
  decide +kernel
def t96201 : CertTree := (.conflictDup 4 6 7 9)
theorem t96201_ok : checkTreeNode 12 85 11 [1,3,0,6,10,7,5,9,8,0,2] [] [] t96201 = true := by
  decide +kernel
def t96200 : CertTree := (.conflictDup 0 3 6 8)
theorem t96200_ok : checkTreeNode 12 85 11 [1,3,10,6,0,7,5,9,8,0,2] [] [] t96200 = true := by
  decide +kernel
def t96199 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t96199_ok : checkTreeNode 12 85 11 [1,3,0,6,0,7,5,9,8,0,2] [10] [] t96199 = true := by
  decide +kernel
def t96198 : CertTree := (.conflictDup 5 7 9 11)
theorem t96198_ok : checkTreeNode 12 85 11 [1,3,0,6,9,7,5,0,8,10,2] [] [] t96198 = true := by
  decide +kernel
def t96197 : CertTree := (.conflictDup 3 5 6 8)
theorem t96197_ok : checkTreeNode 12 85 11 [1,3,0,6,9,7,5,10,8,0,2] [] [] t96197 = true := by
  decide +kernel
def t96196 : CertTree := (.conflictDup 2 4 4 6)
theorem t96196_ok : checkTreeNode 12 85 11 [1,3,10,6,9,7,5,0,8,0,2] [] [] t96196 = true := by
  decide +kernel
def t96195 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t96195_ok : checkTreeNode 12 85 11 [1,3,0,6,9,7,5,0,8,0,2] [10] [] t96195 = true := by
  decide +kernel
def t96194 : CertTree := (.advance 9 11 t134475)
theorem t96194_ok : checkTreeNode 12 85 11 [1,3,0,6,0,7,5,8,10,9,2] [] [] t96194 = true := by
  dsimp only [t96194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134475_ok]
  decide +kernel
def t96193 : CertTree := (.advance 9 11 t134474)
theorem t96193_ok : checkTreeNode 12 85 11 [1,3,0,6,10,7,5,8,0,9,2] [] [] t96193 = true := by
  dsimp only [t96193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134474_ok]
  decide +kernel
def t96192 : CertTree := (.conflictDup 1 3 6 8)
theorem t96192_ok : checkTreeNode 12 85 11 [1,3,10,6,0,7,5,8,0,9,2] [] [] t96192 = true := by
  decide +kernel
def t96191 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t96191_ok : checkTreeNode 12 85 11 [1,3,0,6,0,7,5,8,0,9,2] [10] [] t96191 = true := by
  decide +kernel
def t96190 : CertTree := (.conflictDup 5 7 9 11)
theorem t96190_ok : checkTreeNode 12 85 11 [1,3,0,6,0,7,5,8,9,10,2] [] [] t96190 = true := by
  decide +kernel
def t96189 : CertTree := (.conflictDup 4 6 7 9)
theorem t96189_ok : checkTreeNode 12 85 11 [1,3,0,6,10,7,5,8,9,0,2] [] [] t96189 = true := by
  decide +kernel
def t96188 : CertTree := (.conflictDup 1 3 6 8)
theorem t96188_ok : checkTreeNode 12 85 11 [1,3,10,6,0,7,5,8,9,0,2] [] [] t96188 = true := by
  decide +kernel
def t96187 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t96187_ok : checkTreeNode 12 85 11 [1,3,0,6,0,7,5,8,9,0,2] [10] [] t96187 = true := by
  decide +kernel
def t96186 : CertTree := (.conflictDup 5 7 9 11)
theorem t96186_ok : checkTreeNode 12 85 11 [1,3,0,6,9,7,5,8,0,10,2] [] [] t96186 = true := by
  decide +kernel
def t96185 : CertTree := (.dual 12 [(1,p 0x2e5a922d4816a38b518528a34618830c2)] [])
theorem t96185_ok : checkTreeNode 12 85 11 [1,3,0,6,9,7,5,8,10,0,2] [] [] t96185 = true := by
  decide +kernel
def t96184 : CertTree := (.conflictDup 1 3 6 8)
theorem t96184_ok : checkTreeNode 12 85 11 [1,3,10,6,9,7,5,8,0,0,2] [] [] t96184 = true := by
  decide +kernel
def t96183 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c34518828c2),(1,p 0x175cb4a04a4e2c418820c2),(2,p 0xbae5a5024418820c2),(3,p 0x2e5a521c318818c2),(1,p 0x5a94)] [])
theorem t96183_ok : checkTreeNode 12 85 11 [1,3,0,6,9,7,5,8,0,0,2] [10] [] t96183 = true := by
  decide +kernel
def t96182 : CertTree := (.conflictDup 3 6 8 11)
theorem t96182_ok : checkTreeNode 12 85 11 [1,3,0,6,8,7,5,0,10,9,2] [] [] t96182 = true := by
  decide +kernel
def t96181 : CertTree := (.conflictDup 4 6 6 8)
theorem t96181_ok : checkTreeNode 12 85 11 [1,3,0,6,8,7,5,10,0,9,2] [] [] t96181 = true := by
  decide +kernel
def t96180 : CertTree := (.conflictDup 0 4 4 7)
theorem t96180_ok : checkTreeNode 12 85 11 [1,3,10,6,8,7,5,0,0,9,2] [] [] t96180 = true := by
  decide +kernel
def t96179 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t96179_ok : checkTreeNode 12 85 11 [1,3,0,6,8,7,5,0,0,9,2] [10] [] t96179 = true := by
  decide +kernel
def t96178 : CertTree := (.conflictDup 5 7 9 11)
theorem t96178_ok : checkTreeNode 12 85 11 [1,3,0,6,8,7,5,0,9,10,2] [] [] t96178 = true := by
  decide +kernel
def t96177 : CertTree := (.conflictDup 4 6 6 8)
theorem t96177_ok : checkTreeNode 12 85 11 [1,3,0,6,8,7,5,10,9,0,2] [] [] t96177 = true := by
  decide +kernel
def t96176 : CertTree := (.conflictDup 0 4 4 7)
theorem t96176_ok : checkTreeNode 12 85 11 [1,3,10,6,8,7,5,0,9,0,2] [] [] t96176 = true := by
  decide +kernel
def t96175 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t96175_ok : checkTreeNode 12 85 11 [1,3,0,6,8,7,5,0,9,0,2] [10] [] t96175 = true := by
  decide +kernel
def t96174 : CertTree := (.branch false t134470 [(2,t134471),(5,t134472),(7,t134473)])
theorem t96174_ok : checkTreeNode 12 85 11 [1,3,0,6,7,0,5,0,9,8,2] [] [] t96174 = true := by
  dsimp only [t96174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134470_ok,t134471_ok,t134472_ok,t134473_ok]
  decide +kernel
def t96173 : CertTree := (.branch false t134466 [(2,t134467),(5,t134468),(8,t134469)])
theorem t96173_ok : checkTreeNode 12 85 11 [1,3,0,6,7,0,5,9,0,8,2] [] [] t96173 = true := by
  dsimp only [t96173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134466_ok,t134467_ok,t134468_ok,t134469_ok]
  decide +kernel
def t96172 : CertTree := (.branch false t134462 [(2,t134463),(7,t134464),(8,t134465)])
theorem t96172_ok : checkTreeNode 12 85 11 [1,3,0,6,7,9,5,0,0,8,2] [] [] t96172 = true := by
  dsimp only [t96172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134462_ok,t134463_ok,t134464_ok,t134465_ok]
  decide +kernel
def t96171 : CertTree := (.advance 9 11 t134461)
theorem t96171_ok : checkTreeNode 12 85 11 [1,3,0,6,7,0,5,10,8,9,2] [] [] t96171 = true := by
  dsimp only [t96171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134461_ok]
  decide +kernel
def t96170 : CertTree := (.conflictDup 4 6 8 10)
theorem t96170_ok : checkTreeNode 12 85 11 [1,3,0,6,7,10,5,0,8,9,2] [] [] t96170 = true := by
  decide +kernel
def t96169 : CertTree := (.conflictDup 1 4 8 11)
theorem t96169_ok : checkTreeNode 12 85 11 [1,3,10,6,7,0,5,0,8,9,2] [] [] t96169 = true := by
  decide +kernel
def t96168 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t96168_ok : checkTreeNode 12 85 11 [1,3,0,6,7,0,5,0,8,9,2] [10] [] t96168 = true := by
  decide +kernel
def t96167 : CertTree := (.branch false t134458 [(2,t134459),(5,t134460)])
theorem t96167_ok : checkTreeNode 12 85 11 [1,3,0,6,7,0,5,9,8,10,2] [] [] t96167 = true := by
  dsimp only [t96167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134458_ok,t134459_ok,t134460_ok]
  decide +kernel
def t96166 : CertTree := (.conflictDup 4 6 7 9)
theorem t96166_ok : checkTreeNode 12 85 11 [1,3,0,6,7,10,5,9,8,0,2] [] [] t96166 = true := by
  decide +kernel
def t96165 : CertTree := (.conflictDup 0 3 6 8)
theorem t96165_ok : checkTreeNode 12 85 11 [1,3,10,6,7,0,5,9,8,0,2] [] [] t96165 = true := by
  decide +kernel
def t96164 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t96164_ok : checkTreeNode 12 85 11 [1,3,0,6,7,0,5,9,8,0,2] [10] [] t96164 = true := by
  decide +kernel
def t96163 : CertTree := (.branch false t134455 [(2,t134456),(7,t134457)])
theorem t96163_ok : checkTreeNode 12 85 11 [1,3,0,6,7,9,5,0,8,10,2] [] [] t96163 = true := by
  dsimp only [t96163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134455_ok,t134456_ok,t134457_ok]
  decide +kernel
def t96162 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e2c518828c2)] [])
theorem t96162_ok : checkTreeNode 12 85 11 [1,3,0,6,7,9,5,10,8,0,2] [] [] t96162 = true := by
  decide +kernel
def t96161 : CertTree := (.conflictDup 0 3 5 7)
theorem t96161_ok : checkTreeNode 12 85 11 [1,3,10,6,7,9,5,0,8,0,2] [] [] t96161 = true := by
  decide +kernel
def t96160 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t96160_ok : checkTreeNode 12 85 11 [1,3,0,6,7,9,5,0,8,0,2] [10] [] t96160 = true := by
  decide +kernel
def t96156 : CertTree := (.conflictDup 5 7 8 11)
theorem t96156_ok : checkTreeNode 12 85 11 [1,3,0,0,0,5,10,9,7,6,2] [] [] t96156 = true := by
  decide +kernel
def t96155 : CertTree := (.conflictDup 4 6 8 11)
theorem t96155_ok : checkTreeNode 12 85 11 [1,3,0,0,10,5,0,9,7,6,2] [] [] t96155 = true := by
  decide +kernel
def t96154 : CertTree := (.branch false t134436 [(2,t134437),(4,t134438),(6,t134439)])
theorem t96154_ok : checkTreeNode 12 85 11 [1,3,0,10,0,5,0,9,7,6,2] [] [] t96154 = true := by
  dsimp only [t96154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134436_ok,t134437_ok,t134438_ok,t134439_ok]
  decide +kernel
def t96153 : CertTree := (.conflictDup 1 3 8 10)
theorem t96153_ok : checkTreeNode 12 85 11 [1,3,10,0,0,5,0,9,7,6,2] [] [] t96153 = true := by
  decide +kernel
def t96152 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t96152_ok : checkTreeNode 12 85 11 [1,3,0,0,0,5,0,9,7,6,2] [10] [] t96152 = true := by
  decide +kernel
def t96151 : CertTree := (.branch false t134432 [(2,t134433),(3,t134434),(4,t134435)])
theorem t96151_ok : checkTreeNode 12 85 11 [1,3,0,0,0,5,9,10,7,6,2] [] [] t96151 = true := by
  dsimp only [t96151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134432_ok,t134433_ok,t134434_ok,t134435_ok]
  decide +kernel
def t96150 : CertTree := (.conflictDup 4 6 8 11)
theorem t96150_ok : checkTreeNode 12 85 11 [1,3,0,0,10,5,9,0,7,6,2] [] [] t96150 = true := by
  decide +kernel
def t96149 : CertTree := (.branch false t134428 [(2,t134429),(4,t134430),(7,t134431)])
theorem t96149_ok : checkTreeNode 12 85 11 [1,3,0,10,0,5,9,0,7,6,2] [] [] t96149 = true := by
  dsimp only [t96149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134428_ok,t134429_ok,t134430_ok,t134431_ok]
  decide +kernel
def t96148 : CertTree := (.conflictDup 1 3 8 10)
theorem t96148_ok : checkTreeNode 12 85 11 [1,3,10,0,0,5,9,0,7,6,2] [] [] t96148 = true := by
  decide +kernel
def t96147 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t96147_ok : checkTreeNode 12 85 11 [1,3,0,0,0,5,9,0,7,6,2] [10] [] t96147 = true := by
  decide +kernel
def t96146 : CertTree := (.branch false t134424 [(2,t134425),(3,t134426),(6,t134427)])
theorem t96146_ok : checkTreeNode 12 85 11 [1,3,0,0,9,5,0,10,7,6,2] [] [] t96146 = true := by
  dsimp only [t96146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134424_ok,t134425_ok,t134426_ok,t134427_ok]
  decide +kernel
def t96145 : CertTree := (.conflictDup 5 7 8 11)
theorem t96145_ok : checkTreeNode 12 85 11 [1,3,0,0,9,5,10,0,7,6,2] [] [] t96145 = true := by
  decide +kernel
def t96144 : CertTree := (.branch false t134420 [(2,t134421),(6,t134422),(7,t134423)])
theorem t96144_ok : checkTreeNode 12 85 11 [1,3,0,10,9,5,0,0,7,6,2] [] [] t96144 = true := by
  dsimp only [t96144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134420_ok,t134421_ok,t134422_ok,t134423_ok]
  decide +kernel
def t96143 : CertTree := (.conflictDup 1 3 8 10)
theorem t96143_ok : checkTreeNode 12 85 11 [1,3,10,0,9,5,0,0,7,6,2] [] [] t96143 = true := by
  decide +kernel
def t96142 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t96142_ok : checkTreeNode 12 85 11 [1,3,0,0,9,5,0,0,7,6,2] [10] [] t96142 = true := by
  decide +kernel
def t96141 : CertTree := (.branch false t134416 [(2,t134417),(4,t134418),(6,t134419)])
theorem t96141_ok : checkTreeNode 12 85 11 [1,3,0,9,0,5,0,10,7,6,2] [] [] t96141 = true := by
  dsimp only [t96141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134416_ok,t134417_ok,t134418_ok,t134419_ok]
  decide +kernel
def t96140 : CertTree := (.conflictDup 5 7 8 11)
theorem t96140_ok : checkTreeNode 12 85 11 [1,3,0,9,0,5,10,0,7,6,2] [] [] t96140 = true := by
  decide +kernel
def t96139 : CertTree := (.conflictDup 4 6 8 11)
theorem t96139_ok : checkTreeNode 12 85 11 [1,3,0,9,10,5,0,0,7,6,2] [] [] t96139 = true := by
  decide +kernel
def t96138 : CertTree := (.conflictDup 1 3 8 10)
theorem t96138_ok : checkTreeNode 12 85 11 [1,3,10,9,0,5,0,0,7,6,2] [] [] t96138 = true := by
  decide +kernel
def t96137 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t96137_ok : checkTreeNode 12 85 11 [1,3,0,9,0,5,0,0,7,6,2] [10] [] t96137 = true := by
  decide +kernel
def t96136 : CertTree := (.conflictDup 6 8 8 11)
theorem t96136_ok : checkTreeNode 12 85 11 [1,3,0,0,0,5,10,7,9,6,2] [] [] t96136 = true := by
  decide +kernel
def t96135 : CertTree := (.conflictDup 4 6 8 10)
theorem t96135_ok : checkTreeNode 12 85 11 [1,3,0,0,10,5,0,7,9,6,2] [] [] t96135 = true := by
  decide +kernel
def t96134 : CertTree := (.branch false t134412 [(2,t134413),(4,t134414),(6,t134415)])
theorem t96134_ok : checkTreeNode 12 85 11 [1,3,0,10,0,5,0,7,9,6,2] [] [] t96134 = true := by
  dsimp only [t96134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134412_ok,t134413_ok,t134414_ok,t134415_ok]
  decide +kernel
def t96133 : CertTree := (.dual 10002 [(1429,p 0x1120e61a58841842082102),(714,p 0x111ce61a2108),(2143,p 0x1ce71a2108)] [])
theorem t96133_ok : checkTreeNode 12 85 11 [1,3,10,0,0,5,0,7,9,6,2] [] [] t96133 = true := by
  decide +kernel
def t96132 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t96132_ok : checkTreeNode 12 85 11 [1,3,0,0,0,5,0,7,9,6,2] [10] [] t96132 = true := by
  decide +kernel
def t96131 : CertTree := (.conflictDup 6 8 8 10)
theorem t96131_ok : checkTreeNode 12 85 11 [1,3,0,0,0,5,9,7,10,6,2] [] [] t96131 = true := by
  decide +kernel
def t96130 : CertTree := (.branch false t134408 [(2,t134409),(3,t134410),(8,t134411)])
theorem t96130_ok : checkTreeNode 12 85 11 [1,3,0,0,10,5,9,7,0,6,2] [] [] t96130 = true := by
  dsimp only [t96130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134408_ok,t134409_ok,t134410_ok,t134411_ok]
  decide +kernel
def t96129 : CertTree := (.branch false t134404 [(2,t134405),(4,t134406),(8,t134407)])
theorem t96129_ok : checkTreeNode 12 85 11 [1,3,0,10,0,5,9,7,0,6,2] [] [] t96129 = true := by
  dsimp only [t96129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134404_ok,t134405_ok,t134406_ok,t134407_ok]
  decide +kernel
def t96128 : CertTree := (.conflictDup 0 3 5 7)
theorem t96128_ok : checkTreeNode 12 85 11 [1,3,10,0,0,5,9,7,0,6,2] [] [] t96128 = true := by
  decide +kernel
def t96127 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t96127_ok : checkTreeNode 12 85 11 [1,3,0,0,0,5,9,7,0,6,2] [10] [] t96127 = true := by
  decide +kernel
def t96126 : CertTree := (.branch false t134400 [(2,t134401),(3,t134402),(6,t134403)])
theorem t96126_ok : checkTreeNode 12 85 11 [1,3,0,0,9,5,0,7,10,6,2] [] [] t96126 = true := by
  dsimp only [t96126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134400_ok,t134401_ok,t134402_ok,t134403_ok]
  decide +kernel
def t96125 : CertTree := (.branch false t134396 [(2,t134397),(3,t134398),(8,t134399)])
theorem t96125_ok : checkTreeNode 12 85 11 [1,3,0,0,9,5,10,7,0,6,2] [] [] t96125 = true := by
  dsimp only [t96125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134396_ok,t134397_ok,t134398_ok,t134399_ok]
  decide +kernel
def t96124 : CertTree := (.branch false t134392 [(2,t134393),(6,t134394),(8,t134395)])
theorem t96124_ok : checkTreeNode 12 85 11 [1,3,0,10,9,5,0,7,0,6,2] [] [] t96124 = true := by
  dsimp only [t96124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134392_ok,t134393_ok,t134394_ok,t134395_ok]
  decide +kernel
def t96123 : CertTree := (.conflictDup 0 3 4 6)
theorem t96123_ok : checkTreeNode 12 85 11 [1,3,10,0,9,5,0,7,0,6,2] [] [] t96123 = true := by
  decide +kernel
def t96122 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t96122_ok : checkTreeNode 12 85 11 [1,3,0,0,9,5,0,7,0,6,2] [10] [] t96122 = true := by
  decide +kernel
def t96121 : CertTree := (.branch false t134388 [(2,t134389),(4,t134390),(6,t134391)])
theorem t96121_ok : checkTreeNode 12 85 11 [1,3,0,9,0,5,0,7,10,6,2] [] [] t96121 = true := by
  dsimp only [t96121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134388_ok,t134389_ok,t134390_ok,t134391_ok]
  decide +kernel
def t96120 : CertTree := (.branch false t134384 [(2,t134385),(4,t134386),(8,t134387)])
theorem t96120_ok : checkTreeNode 12 85 11 [1,3,0,9,0,5,10,7,0,6,2] [] [] t96120 = true := by
  dsimp only [t96120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134384_ok,t134385_ok,t134386_ok,t134387_ok]
  decide +kernel
def t96119 : CertTree := (.branch false t134380 [(2,t134381),(6,t134382),(8,t134383)])
theorem t96119_ok : checkTreeNode 12 85 11 [1,3,0,9,10,5,0,7,0,6,2] [] [] t96119 = true := by
  dsimp only [t96119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134380_ok,t134381_ok,t134382_ok,t134383_ok]
  decide +kernel
def t96118 : CertTree := (.branch false t134376 [(4,t134377),(6,t134378),(8,t134379)])
theorem t96118_ok : checkTreeNode 12 85 11 [1,3,10,9,0,5,0,7,0,6,2] [] [] t96118 = true := by
  dsimp only [t96118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134376_ok,t134377_ok,t134378_ok,t134379_ok]
  decide +kernel
def t96117 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t96117_ok : checkTreeNode 12 85 11 [1,3,0,9,0,5,0,7,0,6,2] [10] [] t96117 = true := by
  decide +kernel
def t96116 : CertTree := (.branch false t134372 [(3,t134373),(4,t134374),(6,t134375)])
theorem t96116_ok : checkTreeNode 12 85 11 [1,3,9,0,0,5,0,7,10,6,2] [] [] t96116 = true := by
  dsimp only [t96116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134372_ok,t134373_ok,t134374_ok,t134375_ok]
  decide +kernel
def t96115 : CertTree := (.branch false t134368 [(3,t134369),(4,t134370),(8,t134371)])
theorem t96115_ok : checkTreeNode 12 85 11 [1,3,9,0,0,5,10,7,0,6,2] [] [] t96115 = true := by
  dsimp only [t96115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134368_ok,t134369_ok,t134370_ok,t134371_ok]
  decide +kernel
def t96114 : CertTree := (.branch false t134364 [(3,t134365),(6,t134366),(8,t134367)])
theorem t96114_ok : checkTreeNode 12 85 11 [1,3,9,0,10,5,0,7,0,6,2] [] [] t96114 = true := by
  dsimp only [t96114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134364_ok,t134365_ok,t134366_ok,t134367_ok]
  decide +kernel
def t96113 : CertTree := (.branch false t134360 [(4,t134361),(6,t134362),(8,t134363)])
theorem t96113_ok : checkTreeNode 12 85 11 [1,3,9,10,0,5,0,7,0,6,2] [] [] t96113 = true := by
  dsimp only [t96113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134360_ok,t134361_ok,t134362_ok,t134363_ok]
  decide +kernel
def t96112 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t96112_ok : checkTreeNode 12 85 11 [1,3,9,0,0,5,0,7,0,6,2] [10] [] t96112 = true := by
  decide +kernel
def t58800 : CertTree := (.advance 9 11 t96209)
theorem t58800_ok : checkTreeNode 12 85 10 [1,3,0,6,0,7,5,0,9,8,2] [] [] t58800 = true := by
  dsimp only [t58800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96209_ok]
  decide +kernel
def t58799 : CertTree := (.advance 9 11 t96208)
theorem t58799_ok : checkTreeNode 12 85 10 [1,3,0,6,0,7,5,9,0,8,2] [] [] t58799 = true := by
  dsimp only [t58799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96208_ok]
  decide +kernel
def t58798 : CertTree := (.advance 9 11 t96207)
theorem t58798_ok : checkTreeNode 12 85 10 [1,3,0,6,9,7,5,0,0,8,2] [] [] t58798 = true := by
  dsimp only [t58798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96207_ok]
  decide +kernel
def t58797 : CertTree := (.conflictDup 1 3 5 7)
theorem t58797_ok : checkTreeNode 12 85 10 [1,3,9,6,0,7,5,0,0,8,2] [] [] t58797 = true := by
  decide +kernel
def t58796 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t58796_ok : checkTreeNode 12 85 10 [1,3,0,6,0,7,5,0,0,8,2] [9] [] t58796 = true := by
  decide +kernel
def t58795 : CertTree := (.branch false t96203 [(2,t96204),(4,t96205),(7,t96206)])
theorem t58795_ok : checkTreeNode 12 85 10 [1,3,0,6,0,7,5,0,8,9,2] [] [] t58795 = true := by
  dsimp only [t58795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96203_ok,t96204_ok,t96205_ok,t96206_ok]
  decide +kernel
def t58794 : CertTree := (.branch false t96199 [(2,t96200),(4,t96201),(9,t96202)])
theorem t58794_ok : checkTreeNode 12 85 10 [1,3,0,6,0,7,5,9,8,0,2] [] [] t58794 = true := by
  dsimp only [t58794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96199_ok,t96200_ok,t96201_ok,t96202_ok]
  decide +kernel
def t58793 : CertTree := (.branch false t96195 [(2,t96196),(7,t96197),(9,t96198)])
theorem t58793_ok : checkTreeNode 12 85 10 [1,3,0,6,9,7,5,0,8,0,2] [] [] t58793 = true := by
  dsimp only [t58793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96195_ok,t96196_ok,t96197_ok,t96198_ok]
  decide +kernel
def t58792 : CertTree := (.conflictDup 1 3 5 7)
theorem t58792_ok : checkTreeNode 12 85 10 [1,3,9,6,0,7,5,0,8,0,2] [] [] t58792 = true := by
  decide +kernel
def t58791 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t58791_ok : checkTreeNode 12 85 10 [1,3,0,6,0,7,5,0,8,0,2] [9] [] t58791 = true := by
  decide +kernel
def t58790 : CertTree := (.branch false t96191 [(2,t96192),(4,t96193),(8,t96194)])
theorem t58790_ok : checkTreeNode 12 85 10 [1,3,0,6,0,7,5,8,0,9,2] [] [] t58790 = true := by
  dsimp only [t58790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96191_ok,t96192_ok,t96193_ok,t96194_ok]
  decide +kernel
def t58789 : CertTree := (.branch false t96187 [(2,t96188),(4,t96189),(9,t96190)])
theorem t58789_ok : checkTreeNode 12 85 10 [1,3,0,6,0,7,5,8,9,0,2] [] [] t58789 = true := by
  dsimp only [t58789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96187_ok,t96188_ok,t96189_ok,t96190_ok]
  decide +kernel
def t58788 : CertTree := (.branch false t96183 [(2,t96184),(8,t96185),(9,t96186)])
theorem t58788_ok : checkTreeNode 12 85 10 [1,3,0,6,9,7,5,8,0,0,2] [] [] t58788 = true := by
  dsimp only [t58788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96183_ok,t96184_ok,t96185_ok,t96186_ok]
  decide +kernel
def t58787 : CertTree := (.conflictDup 0 3 6 8)
theorem t58787_ok : checkTreeNode 12 85 10 [1,3,9,6,0,7,5,8,0,0,2] [] [] t58787 = true := by
  decide +kernel
def t58786 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t58786_ok : checkTreeNode 12 85 10 [1,3,0,6,0,7,5,8,0,0,2] [9] [] t58786 = true := by
  decide +kernel
def t58785 : CertTree := (.branch false t96179 [(2,t96180),(7,t96181),(8,t96182)])
theorem t58785_ok : checkTreeNode 12 85 10 [1,3,0,6,8,7,5,0,0,9,2] [] [] t58785 = true := by
  dsimp only [t58785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96179_ok,t96180_ok,t96181_ok,t96182_ok]
  decide +kernel
def t58784 : CertTree := (.branch false t96175 [(2,t96176),(7,t96177),(9,t96178)])
theorem t58784_ok : checkTreeNode 12 85 10 [1,3,0,6,8,7,5,0,9,0,2] [] [] t58784 = true := by
  dsimp only [t58784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96175_ok,t96176_ok,t96177_ok,t96178_ok]
  decide +kernel
def t58783 : CertTree := (.conflictDup 3 5 6 8)
theorem t58783_ok : checkTreeNode 12 85 10 [1,3,0,6,8,7,5,9,0,0,2] [] [] t58783 = true := by
  decide +kernel
def t58782 : CertTree := (.conflictDup 1 3 5 7)
theorem t58782_ok : checkTreeNode 12 85 10 [1,3,9,6,8,7,5,0,0,0,2] [] [] t58782 = true := by
  decide +kernel
def t58781 : CertTree := (.dual 48 [(2,p 0xbaeb968389418420a34518828c2),(1,p 0x5d75c941c420c2c418820c2),(2,p 0x5d75c841c420c24418820c2),(3,p 0x2eba2420e1c318818c2),(1,p 0xb5284210)] [])
theorem t58781_ok : checkTreeNode 12 85 10 [1,3,0,6,8,7,5,0,0,0,2] [9] [] t58781 = true := by
  decide +kernel
def t58780 : CertTree := (.advance 9 11 t96174)
theorem t58780_ok : checkTreeNode 12 85 10 [1,3,0,6,7,0,5,0,9,8,2] [] [] t58780 = true := by
  dsimp only [t58780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96174_ok]
  decide +kernel
def t58779 : CertTree := (.advance 9 11 t96173)
theorem t58779_ok : checkTreeNode 12 85 10 [1,3,0,6,7,0,5,9,0,8,2] [] [] t58779 = true := by
  dsimp only [t58779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96173_ok]
  decide +kernel
def t58778 : CertTree := (.advance 9 11 t96172)
theorem t58778_ok : checkTreeNode 12 85 10 [1,3,0,6,7,9,5,0,0,8,2] [] [] t58778 = true := by
  dsimp only [t58778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96172_ok]
  decide +kernel
def t58777 : CertTree := (.conflictDup 0 3 3 5)
theorem t58777_ok : checkTreeNode 12 85 10 [1,3,9,6,7,0,5,0,0,8,2] [] [] t58777 = true := by
  decide +kernel
def t58776 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t58776_ok : checkTreeNode 12 85 10 [1,3,0,6,7,0,5,0,0,8,2] [9] [] t58776 = true := by
  decide +kernel
def t58775 : CertTree := (.branch false t96168 [(2,t96169),(5,t96170),(7,t96171)])
theorem t58775_ok : checkTreeNode 12 85 10 [1,3,0,6,7,0,5,0,8,9,2] [] [] t58775 = true := by
  dsimp only [t58775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96168_ok,t96169_ok,t96170_ok,t96171_ok]
  decide +kernel
def t58774 : CertTree := (.branch false t96164 [(2,t96165),(5,t96166),(9,t96167)])
theorem t58774_ok : checkTreeNode 12 85 10 [1,3,0,6,7,0,5,9,8,0,2] [] [] t58774 = true := by
  dsimp only [t58774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96164_ok,t96165_ok,t96166_ok,t96167_ok]
  decide +kernel
def t58773 : CertTree := (.branch false t96160 [(2,t96161),(7,t96162),(9,t96163)])
theorem t58773_ok : checkTreeNode 12 85 10 [1,3,0,6,7,9,5,0,8,0,2] [] [] t58773 = true := by
  dsimp only [t58773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96160_ok,t96161_ok,t96162_ok,t96163_ok]
  decide +kernel
def t58772 : CertTree := (.conflictDup 0 3 3 5)
theorem t58772_ok : checkTreeNode 12 85 10 [1,3,9,6,7,0,5,0,8,0,2] [] [] t58772 = true := by
  decide +kernel
def t58771 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t58771_ok : checkTreeNode 12 85 10 [1,3,0,6,7,0,5,0,8,0,2] [9] [] t58771 = true := by
  decide +kernel
def t58767 : CertTree := (.branch false t96152 [(2,t96153),(3,t96154),(4,t96155),(6,t96156)])
theorem t58767_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,0,9,7,6,2] [] [] t58767 = true := by
  dsimp only [t58767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96152_ok,t96153_ok,t96154_ok,t96155_ok,t96156_ok]
  decide +kernel
def t58766 : CertTree := (.branch false t96147 [(2,t96148),(3,t96149),(4,t96150),(7,t96151)])
theorem t58766_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,9,0,7,6,2] [] [] t58766 = true := by
  dsimp only [t58766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96147_ok,t96148_ok,t96149_ok,t96150_ok,t96151_ok]
  decide +kernel
def t58765 : CertTree := (.branch false t96142 [(2,t96143),(3,t96144),(6,t96145),(7,t96146)])
theorem t58765_ok : checkTreeNode 12 85 10 [1,3,0,0,9,5,0,0,7,6,2] [] [] t58765 = true := by
  dsimp only [t58765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96142_ok,t96143_ok,t96144_ok,t96145_ok,t96146_ok]
  decide +kernel
def t58764 : CertTree := (.branch false t96137 [(2,t96138),(4,t96139),(6,t96140),(7,t96141)])
theorem t58764_ok : checkTreeNode 12 85 10 [1,3,0,9,0,5,0,0,7,6,2] [] [] t58764 = true := by
  dsimp only [t58764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96137_ok,t96138_ok,t96139_ok,t96140_ok,t96141_ok]
  decide +kernel
def t58763 : CertTree := (.conflictDup 0 3 8 10)
theorem t58763_ok : checkTreeNode 12 85 10 [1,3,9,0,0,5,0,0,7,6,2] [] [] t58763 = true := by
  decide +kernel
def t58762 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t58762_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,0,0,7,6,2] [9] [] t58762 = true := by
  decide +kernel
def t58761 : CertTree := (.branch false t96132 [(2,t96133),(3,t96134),(4,t96135),(6,t96136)])
theorem t58761_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,0,7,9,6,2] [] [] t58761 = true := by
  dsimp only [t58761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96132_ok,t96133_ok,t96134_ok,t96135_ok,t96136_ok]
  decide +kernel
def t58760 : CertTree := (.branch false t96127 [(2,t96128),(3,t96129),(4,t96130),(8,t96131)])
theorem t58760_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,9,7,0,6,2] [] [] t58760 = true := by
  dsimp only [t58760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96127_ok,t96128_ok,t96129_ok,t96130_ok,t96131_ok]
  decide +kernel
def t58759 : CertTree := (.branch false t96122 [(2,t96123),(3,t96124),(6,t96125),(8,t96126)])
theorem t58759_ok : checkTreeNode 12 85 10 [1,3,0,0,9,5,0,7,0,6,2] [] [] t58759 = true := by
  dsimp only [t58759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96122_ok,t96123_ok,t96124_ok,t96125_ok,t96126_ok]
  decide +kernel
def t58758 : CertTree := (.branch false t96117 [(2,t96118),(4,t96119),(6,t96120),(8,t96121)])
theorem t58758_ok : checkTreeNode 12 85 10 [1,3,0,9,0,5,0,7,0,6,2] [] [] t58758 = true := by
  dsimp only [t58758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96117_ok,t96118_ok,t96119_ok,t96120_ok,t96121_ok]
  decide +kernel
def t58757 : CertTree := (.branch false t96112 [(3,t96113),(4,t96114),(6,t96115),(8,t96116)])
theorem t58757_ok : checkTreeNode 12 85 10 [1,3,9,0,0,5,0,7,0,6,2] [] [] t58757 = true := by
  dsimp only [t58757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96112_ok,t96113_ok,t96114_ok,t96115_ok,t96116_ok]
  decide +kernel
def t58756 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t58756_ok : checkTreeNode 12 85 10 [1,3,0,0,0,5,0,7,0,6,2] [9] [] t58756 = true := by
  decide +kernel
def t31195 : CertTree := (.branch false t58796 [(2,t58797),(4,t58798),(7,t58799),(8,t58800)])
theorem t31195_ok : checkTreeNode 12 85 9 [1,3,0,6,0,7,5,0,0,8,2] [] [] t31195 = true := by
  dsimp only [t31195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58796_ok,t58797_ok,t58798_ok,t58799_ok,t58800_ok]
  decide +kernel
def t31194 : CertTree := (.branch false t58791 [(2,t58792),(4,t58793),(7,t58794),(9,t58795)])
theorem t31194_ok : checkTreeNode 12 85 9 [1,3,0,6,0,7,5,0,8,0,2] [] [] t31194 = true := by
  dsimp only [t31194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58791_ok,t58792_ok,t58793_ok,t58794_ok,t58795_ok]
  decide +kernel
def t31193 : CertTree := (.branch false t58786 [(2,t58787),(4,t58788),(8,t58789),(9,t58790)])
theorem t31193_ok : checkTreeNode 12 85 9 [1,3,0,6,0,7,5,8,0,0,2] [] [] t31193 = true := by
  dsimp only [t31193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58786_ok,t58787_ok,t58788_ok,t58789_ok,t58790_ok]
  decide +kernel
def t31192 : CertTree := (.branch false t58781 [(2,t58782),(7,t58783),(8,t58784),(9,t58785)])
theorem t31192_ok : checkTreeNode 12 85 9 [1,3,0,6,8,7,5,0,0,0,2] [] [] t31192 = true := by
  dsimp only [t31192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58781_ok,t58782_ok,t58783_ok,t58784_ok,t58785_ok]
  decide +kernel
def t31191 : CertTree := (.conflictDup 0 3 5 7)
theorem t31191_ok : checkTreeNode 12 85 9 [1,3,8,6,0,7,5,0,0,0,2] [] [] t31191 = true := by
  decide +kernel
def t31190 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t31190_ok : checkTreeNode 12 85 9 [1,3,0,6,0,7,5,0,0,0,2] [8] [] t31190 = true := by
  decide +kernel
def t31189 : CertTree := (.branch false t58776 [(2,t58777),(5,t58778),(7,t58779),(8,t58780)])
theorem t31189_ok : checkTreeNode 12 85 9 [1,3,0,6,7,0,5,0,0,8,2] [] [] t31189 = true := by
  dsimp only [t31189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58776_ok,t58777_ok,t58778_ok,t58779_ok,t58780_ok]
  decide +kernel
def t31188 : CertTree := (.branch false t58771 [(2,t58772),(5,t58773),(7,t58774),(9,t58775)])
theorem t31188_ok : checkTreeNode 12 85 9 [1,3,0,6,7,0,5,0,8,0,2] [] [] t31188 = true := by
  dsimp only [t31188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58771_ok,t58772_ok,t58773_ok,t58774_ok,t58775_ok]
  decide +kernel
def t31187 : CertTree := (.conflictDup 3 5 6 8)
theorem t31187_ok : checkTreeNode 12 85 9 [1,3,0,6,7,0,5,8,0,0,2] [] [] t31187 = true := by
  decide +kernel
def t31186 : CertTree := (.conflictDup 3 5 5 7)
theorem t31186_ok : checkTreeNode 12 85 9 [1,3,0,6,7,8,5,0,0,0,2] [] [] t31186 = true := by
  decide +kernel
def t31185 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t31185_ok : checkTreeNode 12 85 9 [1,3,8,6,7,0,5,0,0,0,2] [] [] t31185 = true := by
  decide +kernel
def t31184 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c8314398834518828c2),(1,p 0x2ebae4a0e44731431882c418820c2),(2,p 0x2ebae420e447314318824418820c2),(3,p 0x175d121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t31184_ok : checkTreeNode 12 85 9 [1,3,0,6,7,0,5,0,0,0,2] [8] [] t31184 = true := by
  decide +kernel
def t31171 : CertTree := (.branch false t58762 [(2,t58763),(3,t58764),(4,t58765),(6,t58766),(7,t58767)])
theorem t31171_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,0,0,7,6,2] [] [] t31171 = true := by
  dsimp only [t31171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58762_ok,t58763_ok,t58764_ok,t58765_ok,t58766_ok,t58767_ok]
  decide +kernel
def t31170 : CertTree := (.branch false t58756 [(2,t58757),(3,t58758),(4,t58759),(6,t58760),(8,t58761)])
theorem t31170_ok : checkTreeNode 12 85 9 [1,3,0,0,0,5,0,7,0,6,2] [] [] t31170 = true := by
  dsimp only [t31170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58756_ok,t58757_ok,t58758_ok,t58759_ok,t58760_ok,t58761_ok]
  decide +kernel
def t15585 : CertTree := (.branch false t31190 [(2,t31191),(4,t31192),(7,t31193),(8,t31194),(9,t31195)])
theorem t15585_ok : checkTreeNode 12 85 8 [1,3,0,6,0,7,5,0,0,0,2] [] [] t15585 = true := by
  dsimp only [t15585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31190_ok,t31191_ok,t31192_ok,t31193_ok,t31194_ok,t31195_ok]
  decide +kernel
def t15584 : CertTree := (.branch false t31184 [(2,t31185),(5,t31186),(7,t31187),(8,t31188),(9,t31189)])
theorem t15584_ok : checkTreeNode 12 85 8 [1,3,0,6,7,0,5,0,0,0,2] [] [] t15584 = true := by
  dsimp only [t15584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31184_ok,t31185_ok,t31186_ok,t31187_ok,t31188_ok,t31189_ok]
  decide +kernel
def t15583 : CertTree := (.dual 10000 [(294,p 0x2ebae5a0e4d11ca40c51852882942),(294,p 0x2ebae5a0e4d11ca40a51852882942),(294,p 0x5d74c841c89a2948),(883,p 0x5d744841c79a2948),(294,p 0x174d121071e294a)] [])
theorem t15583_ok : checkTreeNode 12 85 8 [1,3,7,6,0,0,5,0,0,0,2] [] [] t15583 = true := by
  decide +kernel
def t15582 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394834518828c2),(1,p 0x5d75c941c89e31482c418820c2),(2,p 0x5d75c841c89e314824418820c2),(3,p 0x5d744841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t15582_ok : checkTreeNode 12 85 8 [1,3,0,6,0,0,5,0,0,0,2] [7] [] t15582 = true := by
  decide +kernel
def t15574 : CertTree := (.advance 9 11 t31171)
theorem t15574_ok : checkTreeNode 12 85 8 [1,3,0,0,0,5,0,0,7,6,2] [] [] t15574 = true := by
  dsimp only [t15574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31171_ok]
  decide +kernel
def t15573 : CertTree := (.advance 9 11 t31170)
theorem t15573_ok : checkTreeNode 12 85 8 [1,3,0,0,0,5,0,7,0,6,2] [] [] t15573 = true := by
  dsimp only [t15573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31170_ok]
  decide +kernel
end Pure12L85
