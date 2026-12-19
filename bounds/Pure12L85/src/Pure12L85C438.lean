import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t186645 : CertTree := (.conflictDup 5 7 7 11)
theorem t186645_ok : checkTreeNode 12 85 14 [1,2,0,9,7,10,13,4,8,6,5] [] [] t186645 = true := by
  decide +kernel
def t186644 : CertTree := (.conflictDup 0 3 3 5)
theorem t186644_ok : checkTreeNode 12 85 14 [1,2,13,9,7,10,0,4,8,6,5] [] [] t186644 = true := by
  decide +kernel
def t186643 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186643_ok : checkTreeNode 12 85 14 [1,2,0,9,7,10,0,4,8,6,5] [13] [] t186643 = true := by
  decide +kernel
def t157854 : CertTree := (.conflictDup 3 5 8 10)
theorem t157854_ok : checkTreeNode 12 85 13 [1,2,0,10,8,7,9,4,12,6,5] [] [] t157854 = true := by
  decide +kernel
def t157853 : CertTree := (.conflictDup 1 4 4 7)
theorem t157853_ok : checkTreeNode 12 85 13 [1,2,12,10,8,7,9,4,0,6,5] [] [] t157853 = true := by
  decide +kernel
def t157852 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t157852_ok : checkTreeNode 12 85 13 [1,2,0,10,8,7,9,4,0,6,5] [12] [] t157852 = true := by
  decide +kernel
def t157851 : CertTree := (.conflictDup 6 8 8 10)
theorem t157851_ok : checkTreeNode 12 85 13 [1,2,0,9,8,7,12,4,10,6,5] [] [] t157851 = true := by
  decide +kernel
def t157850 : CertTree := (.conflictDup 2 4 8 11)
theorem t157850_ok : checkTreeNode 12 85 13 [1,2,12,9,8,7,0,4,10,6,5] [] [] t157850 = true := by
  decide +kernel
def t157849 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t157849_ok : checkTreeNode 12 85 13 [1,2,0,9,8,7,0,4,10,6,5] [12] [] t157849 = true := by
  decide +kernel
def t157848 : CertTree := (.conflictDup 3 5 8 10)
theorem t157848_ok : checkTreeNode 12 85 13 [1,2,0,8,10,7,9,4,12,6,5] [] [] t157848 = true := by
  decide +kernel
def t157847 : CertTree := (.conflictDup 2 4 5 8)
theorem t157847_ok : checkTreeNode 12 85 13 [1,2,12,8,10,7,9,4,0,6,5] [] [] t157847 = true := by
  decide +kernel
def t157846 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t157846_ok : checkTreeNode 12 85 13 [1,2,0,8,10,7,9,4,0,6,5] [12] [] t157846 = true := by
  decide +kernel
def t157845 : CertTree := (.branch false t186643 [(2,t186644),(6,t186645)])
theorem t157845_ok : checkTreeNode 12 85 13 [1,2,0,9,7,10,0,4,8,6,5] [] [] t157845 = true := by
  dsimp only [t157845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186643_ok,t186644_ok,t186645_ok]
  decide +kernel
def t157844 : CertTree := (.conflictDup 5 7 8 10)
theorem t157844_ok : checkTreeNode 12 85 13 [1,2,0,9,7,8,10,4,12,6,5] [] [] t157844 = true := by
  decide +kernel
def t157843 : CertTree := (.conflictDup 1 3 6 8)
theorem t157843_ok : checkTreeNode 12 85 13 [1,2,12,9,7,8,10,4,0,6,5] [] [] t157843 = true := by
  decide +kernel
def t157842 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t157842_ok : checkTreeNode 12 85 13 [1,2,0,9,7,8,10,4,0,6,5] [12] [] t157842 = true := by
  decide +kernel
def t157841 : CertTree := (.conflictDup 5 8 8 11)
theorem t157841_ok : checkTreeNode 12 85 13 [1,2,0,8,7,9,10,4,12,6,5] [] [] t157841 = true := by
  decide +kernel
def t157840 : CertTree := (.conflictDup 1 3 6 8)
theorem t157840_ok : checkTreeNode 12 85 13 [1,2,12,8,7,9,10,4,0,6,5] [] [] t157840 = true := by
  decide +kernel
def t157839 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t157839_ok : checkTreeNode 12 85 13 [1,2,0,8,7,9,10,4,0,6,5] [12] [] t157839 = true := by
  decide +kernel
def t157838 : CertTree := (.conflictDup 5 7 8 10)
theorem t157838_ok : checkTreeNode 12 85 13 [1,2,0,7,9,8,10,4,12,6,5] [] [] t157838 = true := by
  decide +kernel
def t157837 : CertTree := (.conflictDup 1 3 6 8)
theorem t157837_ok : checkTreeNode 12 85 13 [1,2,12,7,9,8,10,4,0,6,5] [] [] t157837 = true := by
  decide +kernel
def t157836 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t157836_ok : checkTreeNode 12 85 13 [1,2,0,7,9,8,10,4,0,6,5] [12] [] t157836 = true := by
  decide +kernel
def t157835 : CertTree := (.conflictDup 5 7 8 11)
theorem t157835_ok : checkTreeNode 12 85 13 [1,2,0,7,8,9,12,4,10,6,5] [] [] t157835 = true := by
  decide +kernel
def t157834 : CertTree := (.conflictDup 1 4 8 11)
theorem t157834_ok : checkTreeNode 12 85 13 [1,2,12,7,8,9,0,4,10,6,5] [] [] t157834 = true := by
  decide +kernel
def t157833 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t157833_ok : checkTreeNode 12 85 13 [1,2,0,7,8,9,0,4,10,6,5] [12] [] t157833 = true := by
  decide +kernel
def t157832 : CertTree := (.conflictDup 5 8 8 11)
theorem t157832_ok : checkTreeNode 12 85 13 [1,2,0,7,8,9,10,4,12,6,5] [] [] t157832 = true := by
  decide +kernel
def t157831 : CertTree := (.conflictDup 1 3 6 8)
theorem t157831_ok : checkTreeNode 12 85 13 [1,2,12,7,8,9,10,4,0,6,5] [] [] t157831 = true := by
  decide +kernel
def t157830 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t157830_ok : checkTreeNode 12 85 13 [1,2,0,7,8,9,10,4,0,6,5] [12] [] t157830 = true := by
  decide +kernel
def t118021 : CertTree := (.branch false t157852 [(2,t157853),(8,t157854)])
theorem t118021_ok : checkTreeNode 12 85 12 [1,2,0,10,8,7,9,4,0,6,5] [] [] t118021 = true := by
  dsimp only [t118021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157852_ok,t157853_ok,t157854_ok]
  decide +kernel
def t118020 : CertTree := (.branch false t157849 [(2,t157850),(6,t157851)])
theorem t118020_ok : checkTreeNode 12 85 12 [1,2,0,9,8,7,0,4,10,6,5] [] [] t118020 = true := by
  dsimp only [t118020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157849_ok,t157850_ok,t157851_ok]
  decide +kernel
def t118019 : CertTree := (.branch false t157846 [(2,t157847),(8,t157848)])
theorem t118019_ok : checkTreeNode 12 85 12 [1,2,0,8,10,7,9,4,0,6,5] [] [] t118019 = true := by
  dsimp only [t118019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157846_ok,t157847_ok,t157848_ok]
  decide +kernel
def t118018 : CertTree := (.advance 7 9 t157845)
theorem t118018_ok : checkTreeNode 12 85 12 [1,2,0,9,7,10,0,4,8,6,5] [] [] t118018 = true := by
  dsimp only [t118018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157845_ok]
  decide +kernel
def t118017 : CertTree := (.branch false t157842 [(2,t157843),(8,t157844)])
theorem t118017_ok : checkTreeNode 12 85 12 [1,2,0,9,7,8,10,4,0,6,5] [] [] t118017 = true := by
  dsimp only [t118017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157842_ok,t157843_ok,t157844_ok]
  decide +kernel
def t118016 : CertTree := (.branch false t157839 [(2,t157840),(8,t157841)])
theorem t118016_ok : checkTreeNode 12 85 12 [1,2,0,8,7,9,10,4,0,6,5] [] [] t118016 = true := by
  dsimp only [t118016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157839_ok,t157840_ok,t157841_ok]
  decide +kernel
def t118015 : CertTree := (.branch false t157836 [(2,t157837),(8,t157838)])
theorem t118015_ok : checkTreeNode 12 85 12 [1,2,0,7,9,8,10,4,0,6,5] [] [] t118015 = true := by
  dsimp only [t118015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157836_ok,t157837_ok,t157838_ok]
  decide +kernel
def t118014 : CertTree := (.branch false t157833 [(2,t157834),(6,t157835)])
theorem t118014_ok : checkTreeNode 12 85 12 [1,2,0,7,8,9,0,4,10,6,5] [] [] t118014 = true := by
  dsimp only [t118014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157833_ok,t157834_ok,t157835_ok]
  decide +kernel
def t118013 : CertTree := (.branch false t157830 [(2,t157831),(8,t157832)])
theorem t118013_ok : checkTreeNode 12 85 12 [1,2,0,7,8,9,10,4,0,6,5] [] [] t118013 = true := by
  dsimp only [t118013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157830_ok,t157831_ok,t157832_ok]
  decide +kernel
def t80334 : CertTree := (.conflictDup 4 6 8 10)
theorem t80334_ok : checkTreeNode 12 85 11 [1,2,0,0,9,7,8,4,10,6,5] [] [] t80334 = true := by
  decide +kernel
def t80333 : CertTree := (.conflictDup 3 5 5 8)
theorem t80333_ok : checkTreeNode 12 85 11 [1,2,0,10,9,7,8,4,0,6,5] [] [] t80333 = true := by
  decide +kernel
def t80332 : CertTree := (.conflictDup 1 3 6 8)
theorem t80332_ok : checkTreeNode 12 85 11 [1,2,10,0,9,7,8,4,0,6,5] [] [] t80332 = true := by
  decide +kernel
def t80331 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t80331_ok : checkTreeNode 12 85 11 [1,2,0,0,9,7,8,4,0,6,5] [10] [] t80331 = true := by
  decide +kernel
def t80330 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t80330_ok : checkTreeNode 12 85 11 [1,2,0,9,0,7,8,4,10,6,5] [] [] t80330 = true := by
  decide +kernel
def t80329 : CertTree := (.conflictDup 3 5 5 8)
theorem t80329_ok : checkTreeNode 12 85 11 [1,2,0,9,10,7,8,4,0,6,5] [] [] t80329 = true := by
  decide +kernel
def t80328 : CertTree := (.conflictDup 1 3 6 8)
theorem t80328_ok : checkTreeNode 12 85 11 [1,2,10,9,0,7,8,4,0,6,5] [] [] t80328 = true := by
  decide +kernel
def t80327 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t80327_ok : checkTreeNode 12 85 11 [1,2,0,9,0,7,8,4,0,6,5] [10] [] t80327 = true := by
  decide +kernel
def t80326 : CertTree := (.conflictDup 5 7 8 10)
theorem t80326_ok : checkTreeNode 12 85 11 [1,2,0,0,8,7,9,4,10,6,5] [] [] t80326 = true := by
  decide +kernel
def t80325 : CertTree := (.advance 9 11 t118021)
theorem t80325_ok : checkTreeNode 12 85 11 [1,2,0,10,8,7,9,4,0,6,5] [] [] t80325 = true := by
  dsimp only [t80325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118021_ok]
  decide +kernel
def t80324 : CertTree := (.conflictDup 0 3 6 8)
theorem t80324_ok : checkTreeNode 12 85 11 [1,2,10,0,8,7,9,4,0,6,5] [] [] t80324 = true := by
  decide +kernel
def t80323 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t80323_ok : checkTreeNode 12 85 11 [1,2,0,0,8,7,9,4,0,6,5] [10] [] t80323 = true := by
  decide +kernel
def t80322 : CertTree := (.advance 9 11 t118020)
theorem t80322_ok : checkTreeNode 12 85 11 [1,2,0,9,8,7,0,4,10,6,5] [] [] t80322 = true := by
  dsimp only [t80322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118020_ok]
  decide +kernel
def t80321 : CertTree := (.conflictDup 3 5 5 7)
theorem t80321_ok : checkTreeNode 12 85 11 [1,2,0,9,8,7,10,4,0,6,5] [] [] t80321 = true := by
  decide +kernel
def t80320 : CertTree := (.dual 10001 [(588,p 0x2e5a5044839839ca),(1177,p 0x1729282241cc),(588,p 0x25292241cc)] [])
theorem t80320_ok : checkTreeNode 12 85 11 [1,2,10,9,8,7,0,4,0,6,5] [] [] t80320 = true := by
  decide +kernel
def t80319 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t80319_ok : checkTreeNode 12 85 11 [1,2,0,9,8,7,0,4,0,6,5] [10] [] t80319 = true := by
  decide +kernel
def t80318 : CertTree := (.conflictDup 5 7 8 10)
theorem t80318_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,9,4,10,6,5] [] [] t80318 = true := by
  decide +kernel
def t80317 : CertTree := (.advance 9 11 t118019)
theorem t80317_ok : checkTreeNode 12 85 11 [1,2,0,8,10,7,9,4,0,6,5] [] [] t80317 = true := by
  dsimp only [t80317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118019_ok]
  decide +kernel
def t80316 : CertTree := (.conflictDup 0 3 6 8)
theorem t80316_ok : checkTreeNode 12 85 11 [1,2,10,8,0,7,9,4,0,6,5] [] [] t80316 = true := by
  decide +kernel
def t80315 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t80315_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,9,4,0,6,5] [10] [] t80315 = true := by
  decide +kernel
def t80314 : CertTree := (.conflictDup 4 6 8 10)
theorem t80314_ok : checkTreeNode 12 85 11 [1,2,0,8,9,7,0,4,10,6,5] [] [] t80314 = true := by
  decide +kernel
def t80313 : CertTree := (.conflictDup 3 5 5 7)
theorem t80313_ok : checkTreeNode 12 85 11 [1,2,0,8,9,7,10,4,0,6,5] [] [] t80313 = true := by
  decide +kernel
def t80312 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t80312_ok : checkTreeNode 12 85 11 [1,2,10,8,9,7,0,4,0,6,5] [] [] t80312 = true := by
  decide +kernel
def t80311 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t80311_ok : checkTreeNode 12 85 11 [1,2,0,8,9,7,0,4,0,6,5] [10] [] t80311 = true := by
  decide +kernel
def t80310 : CertTree := (.conflictDup 6 8 8 10)
theorem t80310_ok : checkTreeNode 12 85 11 [1,2,0,9,7,0,10,4,8,6,5] [] [] t80310 = true := by
  decide +kernel
def t80309 : CertTree := (.advance 9 11 t118018)
theorem t80309_ok : checkTreeNode 12 85 11 [1,2,0,9,7,10,0,4,8,6,5] [] [] t80309 = true := by
  dsimp only [t80309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118018_ok]
  decide +kernel
def t80308 : CertTree := (.conflictDup 2 4 8 11)
theorem t80308_ok : checkTreeNode 12 85 11 [1,2,10,9,7,0,0,4,8,6,5] [] [] t80308 = true := by
  decide +kernel
def t80307 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t80307_ok : checkTreeNode 12 85 11 [1,2,0,9,7,0,0,4,8,6,5] [10] [] t80307 = true := by
  decide +kernel
def t80306 : CertTree := (.conflictDup 5 8 8 11)
theorem t80306_ok : checkTreeNode 12 85 11 [1,2,0,0,7,9,8,4,10,6,5] [] [] t80306 = true := by
  decide +kernel
def t80305 : CertTree := (.conflictDup 3 5 5 7)
theorem t80305_ok : checkTreeNode 12 85 11 [1,2,0,10,7,9,8,4,0,6,5] [] [] t80305 = true := by
  decide +kernel
def t80304 : CertTree := (.conflictDup 1 3 6 8)
theorem t80304_ok : checkTreeNode 12 85 11 [1,2,10,0,7,9,8,4,0,6,5] [] [] t80304 = true := by
  decide +kernel
def t80303 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t80303_ok : checkTreeNode 12 85 11 [1,2,0,0,7,9,8,4,0,6,5] [10] [] t80303 = true := by
  decide +kernel
def t80302 : CertTree := (.conflictDup 5 8 8 11)
theorem t80302_ok : checkTreeNode 12 85 11 [1,2,0,0,7,8,9,4,10,6,5] [] [] t80302 = true := by
  decide +kernel
def t80301 : CertTree := (.conflictDup 3 5 5 7)
theorem t80301_ok : checkTreeNode 12 85 11 [1,2,0,10,7,8,9,4,0,6,5] [] [] t80301 = true := by
  decide +kernel
def t80300 : CertTree := (.conflictDup 0 3 6 8)
theorem t80300_ok : checkTreeNode 12 85 11 [1,2,10,0,7,8,9,4,0,6,5] [] [] t80300 = true := by
  decide +kernel
def t80299 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t80299_ok : checkTreeNode 12 85 11 [1,2,0,0,7,8,9,4,0,6,5] [10] [] t80299 = true := by
  decide +kernel
def t80298 : CertTree := (.conflictDup 3 5 8 10)
theorem t80298_ok : checkTreeNode 12 85 11 [1,2,0,9,7,8,0,4,10,6,5] [] [] t80298 = true := by
  decide +kernel
def t80297 : CertTree := (.advance 9 11 t118017)
theorem t80297_ok : checkTreeNode 12 85 11 [1,2,0,9,7,8,10,4,0,6,5] [] [] t80297 = true := by
  dsimp only [t80297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118017_ok]
  decide +kernel
def t80296 : CertTree := (.dual 10001 [(588,p 0x2e5a5044839839ca),(1177,p 0x1729282241cc),(588,p 0x25292241cc)] [])
theorem t80296_ok : checkTreeNode 12 85 11 [1,2,10,9,7,8,0,4,0,6,5] [] [] t80296 = true := by
  decide +kernel
def t80295 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t80295_ok : checkTreeNode 12 85 11 [1,2,0,9,7,8,0,4,0,6,5] [10] [] t80295 = true := by
  decide +kernel
def t80294 : CertTree := (.conflictDup 4 6 8 10)
theorem t80294_ok : checkTreeNode 12 85 11 [1,2,0,8,7,9,0,4,10,6,5] [] [] t80294 = true := by
  decide +kernel
def t80293 : CertTree := (.advance 9 11 t118016)
theorem t80293_ok : checkTreeNode 12 85 11 [1,2,0,8,7,9,10,4,0,6,5] [] [] t80293 = true := by
  dsimp only [t80293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118016_ok]
  decide +kernel
def t80292 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t80292_ok : checkTreeNode 12 85 11 [1,2,10,8,7,9,0,4,0,6,5] [] [] t80292 = true := by
  decide +kernel
def t80291 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t80291_ok : checkTreeNode 12 85 11 [1,2,0,8,7,9,0,4,0,6,5] [10] [] t80291 = true := by
  decide +kernel
def t80290 : CertTree := (.conflictDup 5 8 8 11)
theorem t80290_ok : checkTreeNode 12 85 11 [1,2,0,7,0,9,8,4,10,6,5] [] [] t80290 = true := by
  decide +kernel
def t80289 : CertTree := (.conflictDup 3 5 5 7)
theorem t80289_ok : checkTreeNode 12 85 11 [1,2,0,7,10,9,8,4,0,6,5] [] [] t80289 = true := by
  decide +kernel
def t80288 : CertTree := (.conflictDup 1 3 6 8)
theorem t80288_ok : checkTreeNode 12 85 11 [1,2,10,7,0,9,8,4,0,6,5] [] [] t80288 = true := by
  decide +kernel
def t80287 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t80287_ok : checkTreeNode 12 85 11 [1,2,0,7,0,9,8,4,0,6,5] [10] [] t80287 = true := by
  decide +kernel
def t80286 : CertTree := (.conflictDup 5 8 8 11)
theorem t80286_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,9,4,10,6,5] [] [] t80286 = true := by
  decide +kernel
def t80285 : CertTree := (.conflictDup 3 5 5 7)
theorem t80285_ok : checkTreeNode 12 85 11 [1,2,0,7,10,8,9,4,0,6,5] [] [] t80285 = true := by
  decide +kernel
def t80284 : CertTree := (.conflictDup 0 3 6 8)
theorem t80284_ok : checkTreeNode 12 85 11 [1,2,10,7,0,8,9,4,0,6,5] [] [] t80284 = true := by
  decide +kernel
def t80283 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t80283_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,9,4,0,6,5] [10] [] t80283 = true := by
  decide +kernel
def t80282 : CertTree := (.conflictDup 3 5 8 10)
theorem t80282_ok : checkTreeNode 12 85 11 [1,2,0,7,9,8,0,4,10,6,5] [] [] t80282 = true := by
  decide +kernel
def t80281 : CertTree := (.advance 9 11 t118015)
theorem t80281_ok : checkTreeNode 12 85 11 [1,2,0,7,9,8,10,4,0,6,5] [] [] t80281 = true := by
  dsimp only [t80281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118015_ok]
  decide +kernel
def t80280 : CertTree := (.conflictDup 2 4 4 6)
theorem t80280_ok : checkTreeNode 12 85 11 [1,2,10,7,9,8,0,4,0,6,5] [] [] t80280 = true := by
  decide +kernel
def t80279 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t80279_ok : checkTreeNode 12 85 11 [1,2,0,7,9,8,0,4,0,6,5] [10] [] t80279 = true := by
  decide +kernel
def t80278 : CertTree := (.advance 9 11 t118014)
theorem t80278_ok : checkTreeNode 12 85 11 [1,2,0,7,8,9,0,4,10,6,5] [] [] t80278 = true := by
  dsimp only [t80278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118014_ok]
  decide +kernel
def t80277 : CertTree := (.advance 9 11 t118013)
theorem t80277_ok : checkTreeNode 12 85 11 [1,2,0,7,8,9,10,4,0,6,5] [] [] t80277 = true := by
  dsimp only [t80277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118013_ok]
  decide +kernel
def t80276 : CertTree := (.conflictDup 2 4 4 6)
theorem t80276_ok : checkTreeNode 12 85 11 [1,2,10,7,8,9,0,4,0,6,5] [] [] t80276 = true := by
  decide +kernel
def t80275 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t80275_ok : checkTreeNode 12 85 11 [1,2,0,7,8,9,0,4,0,6,5] [10] [] t80275 = true := by
  decide +kernel
def t44486 : CertTree := (.conflictDup 5 7 8 10)
theorem t44486_ok : checkTreeNode 12 85 10 [1,2,0,0,0,7,8,4,9,6,5] [] [] t44486 = true := by
  decide +kernel
def t44485 : CertTree := (.branch false t80331 [(2,t80332),(3,t80333),(8,t80334)])
theorem t44485_ok : checkTreeNode 12 85 10 [1,2,0,0,9,7,8,4,0,6,5] [] [] t44485 = true := by
  dsimp only [t44485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80331_ok,t80332_ok,t80333_ok,t80334_ok]
  decide +kernel
def t44484 : CertTree := (.branch false t80327 [(2,t80328),(4,t80329),(8,t80330)])
theorem t44484_ok : checkTreeNode 12 85 10 [1,2,0,9,0,7,8,4,0,6,5] [] [] t44484 = true := by
  dsimp only [t44484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80327_ok,t80328_ok,t80329_ok,t80330_ok]
  decide +kernel
def t44483 : CertTree := (.conflictDup 1 3 9 11)
theorem t44483_ok : checkTreeNode 12 85 10 [1,2,9,0,0,7,8,4,0,6,5] [] [] t44483 = true := by
  decide +kernel
def t44482 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t44482_ok : checkTreeNode 12 85 10 [1,2,0,0,0,7,8,4,0,6,5] [9] [] t44482 = true := by
  decide +kernel
def t44481 : CertTree := (.conflictDup 4 6 8 10)
theorem t44481_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,0,4,9,6,5] [] [] t44481 = true := by
  decide +kernel
def t44480 : CertTree := (.branch false t80323 [(2,t80324),(3,t80325),(8,t80326)])
theorem t44480_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,9,4,0,6,5] [] [] t44480 = true := by
  dsimp only [t44480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80323_ok,t80324_ok,t80325_ok,t80326_ok]
  decide +kernel
def t44479 : CertTree := (.branch false t80319 [(2,t80320),(6,t80321),(8,t80322)])
theorem t44479_ok : checkTreeNode 12 85 10 [1,2,0,9,8,7,0,4,0,6,5] [] [] t44479 = true := by
  dsimp only [t44479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80319_ok,t80320_ok,t80321_ok,t80322_ok]
  decide +kernel
def t44478 : CertTree := (.conflictDup 1 3 9 11)
theorem t44478_ok : checkTreeNode 12 85 10 [1,2,9,0,8,7,0,4,0,6,5] [] [] t44478 = true := by
  decide +kernel
def t44477 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t44477_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,0,4,0,6,5] [9] [] t44477 = true := by
  decide +kernel
def t44476 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t44476_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,0,4,9,6,5] [] [] t44476 = true := by
  decide +kernel
def t44475 : CertTree := (.branch false t80315 [(2,t80316),(4,t80317),(8,t80318)])
theorem t44475_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,9,4,0,6,5] [] [] t44475 = true := by
  dsimp only [t44475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80315_ok,t80316_ok,t80317_ok,t80318_ok]
  decide +kernel
def t44474 : CertTree := (.branch false t80311 [(2,t80312),(6,t80313),(8,t80314)])
theorem t44474_ok : checkTreeNode 12 85 10 [1,2,0,8,9,7,0,4,0,6,5] [] [] t44474 = true := by
  dsimp only [t44474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80311_ok,t80312_ok,t80313_ok,t80314_ok]
  decide +kernel
def t44473 : CertTree := (.conflictDup 1 3 9 11)
theorem t44473_ok : checkTreeNode 12 85 10 [1,2,9,8,0,7,0,4,0,6,5] [] [] t44473 = true := by
  decide +kernel
def t44472 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t44472_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,0,4,0,6,5] [9] [] t44472 = true := by
  decide +kernel
def t44471 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t44471_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,9,4,8,6,5] [] [] t44471 = true := by
  decide +kernel
def t44470 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t44470_ok : checkTreeNode 12 85 10 [1,2,0,0,7,9,0,4,8,6,5] [] [] t44470 = true := by
  decide +kernel
def t44469 : CertTree := (.branch false t80307 [(2,t80308),(5,t80309),(6,t80310)])
theorem t44469_ok : checkTreeNode 12 85 10 [1,2,0,9,7,0,0,4,8,6,5] [] [] t44469 = true := by
  dsimp only [t44469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80307_ok,t80308_ok,t80309_ok,t80310_ok]
  decide +kernel
def t44468 : CertTree := (.conflictDup 1 3 9 11)
theorem t44468_ok : checkTreeNode 12 85 10 [1,2,9,0,7,0,0,4,8,6,5] [] [] t44468 = true := by
  decide +kernel
def t44467 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t44467_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,0,4,8,6,5] [9] [] t44467 = true := by
  decide +kernel
def t44466 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t44466_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,8,4,9,6,5] [] [] t44466 = true := by
  decide +kernel
def t44465 : CertTree := (.branch false t80303 [(2,t80304),(3,t80305),(8,t80306)])
theorem t44465_ok : checkTreeNode 12 85 10 [1,2,0,0,7,9,8,4,0,6,5] [] [] t44465 = true := by
  dsimp only [t44465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80303_ok,t80304_ok,t80305_ok,t80306_ok]
  decide +kernel
def t44464 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t44464_ok : checkTreeNode 12 85 10 [1,2,0,9,7,0,8,4,0,6,5] [] [] t44464 = true := by
  decide +kernel
def t44463 : CertTree := (.conflictDup 1 3 9 11)
theorem t44463_ok : checkTreeNode 12 85 10 [1,2,9,0,7,0,8,4,0,6,5] [] [] t44463 = true := by
  decide +kernel
def t44462 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t44462_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,8,4,0,6,5] [9] [] t44462 = true := by
  decide +kernel
def t44461 : CertTree := (.conflictDup 4 6 8 10)
theorem t44461_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,0,4,9,6,5] [] [] t44461 = true := by
  decide +kernel
def t44460 : CertTree := (.branch false t80299 [(2,t80300),(3,t80301),(8,t80302)])
theorem t44460_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,9,4,0,6,5] [] [] t44460 = true := by
  dsimp only [t44460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80299_ok,t80300_ok,t80301_ok,t80302_ok]
  decide +kernel
def t44459 : CertTree := (.branch false t80295 [(2,t80296),(6,t80297),(8,t80298)])
theorem t44459_ok : checkTreeNode 12 85 10 [1,2,0,9,7,8,0,4,0,6,5] [] [] t44459 = true := by
  dsimp only [t44459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80295_ok,t80296_ok,t80297_ok,t80298_ok]
  decide +kernel
def t44458 : CertTree := (.conflictDup 1 3 9 11)
theorem t44458_ok : checkTreeNode 12 85 10 [1,2,9,0,7,8,0,4,0,6,5] [] [] t44458 = true := by
  decide +kernel
def t44457 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t44457_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,0,4,0,6,5] [9] [] t44457 = true := by
  decide +kernel
def t44456 : CertTree := (.conflictDup 3 5 8 10)
theorem t44456_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,0,4,9,6,5] [] [] t44456 = true := by
  decide +kernel
def t44455 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t44455_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,9,4,0,6,5] [] [] t44455 = true := by
  decide +kernel
def t44454 : CertTree := (.branch false t80291 [(2,t80292),(6,t80293),(8,t80294)])
theorem t44454_ok : checkTreeNode 12 85 10 [1,2,0,8,7,9,0,4,0,6,5] [] [] t44454 = true := by
  dsimp only [t44454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80291_ok,t80292_ok,t80293_ok,t80294_ok]
  decide +kernel
def t44453 : CertTree := (.conflictDup 1 3 9 11)
theorem t44453_ok : checkTreeNode 12 85 10 [1,2,9,8,7,0,0,4,0,6,5] [] [] t44453 = true := by
  decide +kernel
def t44452 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t44452_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,0,4,0,6,5] [9] [] t44452 = true := by
  decide +kernel
def t44451 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t44451_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,8,4,9,6,5] [] [] t44451 = true := by
  decide +kernel
def t44450 : CertTree := (.branch false t80287 [(2,t80288),(4,t80289),(8,t80290)])
theorem t44450_ok : checkTreeNode 12 85 10 [1,2,0,7,0,9,8,4,0,6,5] [] [] t44450 = true := by
  dsimp only [t44450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80287_ok,t80288_ok,t80289_ok,t80290_ok]
  decide +kernel
def t44449 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t44449_ok : checkTreeNode 12 85 10 [1,2,0,7,9,0,8,4,0,6,5] [] [] t44449 = true := by
  decide +kernel
def t44448 : CertTree := (.conflictDup 1 3 9 11)
theorem t44448_ok : checkTreeNode 12 85 10 [1,2,9,7,0,0,8,4,0,6,5] [] [] t44448 = true := by
  decide +kernel
def t44447 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t44447_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,8,4,0,6,5] [9] [] t44447 = true := by
  decide +kernel
def t44446 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t44446_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,0,4,9,6,5] [] [] t44446 = true := by
  decide +kernel
def t44445 : CertTree := (.branch false t80283 [(2,t80284),(4,t80285),(8,t80286)])
theorem t44445_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,9,4,0,6,5] [] [] t44445 = true := by
  dsimp only [t44445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80283_ok,t80284_ok,t80285_ok,t80286_ok]
  decide +kernel
def t44444 : CertTree := (.branch false t80279 [(2,t80280),(6,t80281),(8,t80282)])
theorem t44444_ok : checkTreeNode 12 85 10 [1,2,0,7,9,8,0,4,0,6,5] [] [] t44444 = true := by
  dsimp only [t44444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80279_ok,t80280_ok,t80281_ok,t80282_ok]
  decide +kernel
def t44443 : CertTree := (.conflictDup 1 3 9 11)
theorem t44443_ok : checkTreeNode 12 85 10 [1,2,9,7,0,8,0,4,0,6,5] [] [] t44443 = true := by
  decide +kernel
def t44442 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t44442_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,0,4,0,6,5] [9] [] t44442 = true := by
  decide +kernel
def t44441 : CertTree := (.conflictDup 3 5 8 10)
theorem t44441_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,0,4,9,6,5] [] [] t44441 = true := by
  decide +kernel
def t44440 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t44440_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,9,4,0,6,5] [] [] t44440 = true := by
  decide +kernel
def t44439 : CertTree := (.branch false t80275 [(2,t80276),(6,t80277),(8,t80278)])
theorem t44439_ok : checkTreeNode 12 85 10 [1,2,0,7,8,9,0,4,0,6,5] [] [] t44439 = true := by
  dsimp only [t44439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80275_ok,t80276_ok,t80277_ok,t80278_ok]
  decide +kernel
def t44438 : CertTree := (.conflictDup 1 3 9 11)
theorem t44438_ok : checkTreeNode 12 85 10 [1,2,9,7,8,0,0,4,0,6,5] [] [] t44438 = true := by
  decide +kernel
def t44437 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t44437_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,0,4,0,6,5] [9] [] t44437 = true := by
  decide +kernel
def t22508 : CertTree := (.dual 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34d1c318818c2)] [])
theorem t22508_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,0,4,8,6,5] [] [] t22508 = true := by
  decide +kernel
def t22507 : CertTree := (.branch false t44482 [(2,t44483),(3,t44484),(4,t44485),(8,t44486)])
theorem t22507_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,8,4,0,6,5] [] [] t22507 = true := by
  dsimp only [t22507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44482_ok,t44483_ok,t44484_ok,t44485_ok,t44486_ok]
  decide +kernel
def t22506 : CertTree := (.branch false t44477 [(2,t44478),(3,t44479),(6,t44480),(8,t44481)])
theorem t22506_ok : checkTreeNode 12 85 9 [1,2,0,0,8,7,0,4,0,6,5] [] [] t22506 = true := by
  dsimp only [t22506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44477_ok,t44478_ok,t44479_ok,t44480_ok,t44481_ok]
  decide +kernel
def t22505 : CertTree := (.branch false t44472 [(2,t44473),(4,t44474),(6,t44475),(8,t44476)])
theorem t22505_ok : checkTreeNode 12 85 9 [1,2,0,8,0,7,0,4,0,6,5] [] [] t22505 = true := by
  dsimp only [t22505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44472_ok,t44473_ok,t44474_ok,t44475_ok,t44476_ok]
  decide +kernel
def t22504 : CertTree := (.conflictDup 0 3 9 11)
theorem t22504_ok : checkTreeNode 12 85 9 [1,2,8,0,0,7,0,4,0,6,5] [] [] t22504 = true := by
  decide +kernel
def t22503 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t22503_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,0,4,0,6,5] [8] [] t22503 = true := by
  decide +kernel
def t22502 : CertTree := (.branch false t44467 [(2,t44468),(3,t44469),(5,t44470),(6,t44471)])
theorem t22502_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,0,4,8,6,5] [] [] t22502 = true := by
  dsimp only [t22502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44467_ok,t44468_ok,t44469_ok,t44470_ok,t44471_ok]
  decide +kernel
def t22501 : CertTree := (.branch false t44462 [(2,t44463),(3,t44464),(5,t44465),(8,t44466)])
theorem t22501_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,8,4,0,6,5] [] [] t22501 = true := by
  dsimp only [t22501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44462_ok,t44463_ok,t44464_ok,t44465_ok,t44466_ok]
  decide +kernel
def t22500 : CertTree := (.branch false t44457 [(2,t44458),(3,t44459),(6,t44460),(8,t44461)])
theorem t22500_ok : checkTreeNode 12 85 9 [1,2,0,0,7,8,0,4,0,6,5] [] [] t22500 = true := by
  dsimp only [t22500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44457_ok,t44458_ok,t44459_ok,t44460_ok,t44461_ok]
  decide +kernel
def t22499 : CertTree := (.branch false t44452 [(2,t44453),(5,t44454),(6,t44455),(8,t44456)])
theorem t22499_ok : checkTreeNode 12 85 9 [1,2,0,8,7,0,0,4,0,6,5] [] [] t22499 = true := by
  dsimp only [t22499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44452_ok,t44453_ok,t44454_ok,t44455_ok,t44456_ok]
  decide +kernel
def t22498 : CertTree := (.conflictDup 0 3 9 11)
theorem t22498_ok : checkTreeNode 12 85 9 [1,2,8,0,7,0,0,4,0,6,5] [] [] t22498 = true := by
  decide +kernel
def t22497 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t22497_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,0,4,0,6,5] [8] [] t22497 = true := by
  decide +kernel
def t22496 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x1e6962948)] [])
theorem t22496_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,0,4,8,6,5] [] [] t22496 = true := by
  decide +kernel
def t22495 : CertTree := (.branch false t44447 [(2,t44448),(4,t44449),(5,t44450),(8,t44451)])
theorem t22495_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,8,4,0,6,5] [] [] t22495 = true := by
  dsimp only [t22495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44447_ok,t44448_ok,t44449_ok,t44450_ok,t44451_ok]
  decide +kernel
def t22494 : CertTree := (.branch false t44442 [(2,t44443),(4,t44444),(6,t44445),(8,t44446)])
theorem t22494_ok : checkTreeNode 12 85 9 [1,2,0,7,0,8,0,4,0,6,5] [] [] t22494 = true := by
  dsimp only [t22494, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44442_ok,t44443_ok,t44444_ok,t44445_ok,t44446_ok]
  decide +kernel
def t22493 : CertTree := (.branch false t44437 [(2,t44438),(5,t44439),(6,t44440),(8,t44441)])
theorem t22493_ok : checkTreeNode 12 85 9 [1,2,0,7,8,0,0,4,0,6,5] [] [] t22493 = true := by
  dsimp only [t22493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t44437_ok,t44438_ok,t44439_ok,t44440_ok,t44441_ok]
  decide +kernel
def t22492 : CertTree := (.conflictDup 0 3 9 11)
theorem t22492_ok : checkTreeNode 12 85 9 [1,2,8,7,0,0,0,4,0,6,5] [] [] t22492 = true := by
  decide +kernel
def t22491 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t22491_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,0,4,0,6,5] [8] [] t22491 = true := by
  decide +kernel
def t10881 : CertTree := (.conflictDup 7 9 9 11)
theorem t10881_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,0,4,7,6,5] [] [] t10881 = true := by
  decide +kernel
def t10880 : CertTree := (.conflictDup 6 8 9 11)
theorem t10880_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,7,4,0,6,5] [] [] t10880 = true := by
  decide +kernel
def t10879 : CertTree := (.branch false t22503 [(2,t22504),(3,t22505),(4,t22506),(6,t22507),(8,t22508)])
theorem t10879_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,0,4,0,6,5] [] [] t10879 = true := by
  dsimp only [t10879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22503_ok,t22504_ok,t22505_ok,t22506_ok,t22507_ok,t22508_ok]
  decide +kernel
def t10878 : CertTree := (.branch false t22497 [(2,t22498),(3,t22499),(5,t22500),(6,t22501),(8,t22502)])
theorem t10878_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,0,4,0,6,5] [] [] t10878 = true := by
  dsimp only [t10878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22497_ok,t22498_ok,t22499_ok,t22500_ok,t22501_ok,t22502_ok]
  decide +kernel
def t10877 : CertTree := (.branch false t22491 [(2,t22492),(4,t22493),(5,t22494),(6,t22495),(8,t22496)])
theorem t10877_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,0,4,0,6,5] [] [] t10877 = true := by
  dsimp only [t10877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22491_ok,t22492_ok,t22493_ok,t22494_ok,t22495_ok,t22496_ok]
  decide +kernel
def t10876 : CertTree := (.dual 10000 [(714,p 0x172d282279a58841842082102),(1429,p 0x152528226962108),(1428,p 0x25291e6962108),(3572,p 0x1e6962108),(1428,p 0x1a294a)] [])
theorem t10876_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,0,4,0,6,5] [] [] t10876 = true := by
  decide +kernel
def t10875 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f34518828c2),(1,p 0x2e5a504d13cd2c418820c2),(2,p 0x2e5a504513cd24418820c2),(3,p 0x5a5244f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t10875_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,0,4,0,6,5] [7] [] t10875 = true := by
  decide +kernel
def t4485 : CertTree := (.dual 9999 [(1111,p 0x5cb524aa679e58841842082102),(833,p 0x5cb52499e79a58841842082102),(278,p 0x5ca52499e69a2108),(278,p 0x294a2279a294a),(1944,p 0x2279a294a),(278,p 0x79a294a)] [])
theorem t4485_ok : checkTreeNode 12 85 7 [1,2,6,0,0,0,0,0,4,0,5] [] [] t4485 = true := by
  decide +kernel
def t4484 : CertTree := (.dual 48 [(2,p 0xb96a4975d344f34518828c2),(1,p 0xb96a4974d13cd2c418820c2),(2,p 0xb96a4974513cd24418820c2),(3,p 0xb96a49144f34b1c318818c2),(1,p 0xb52889e6962108)] [])
theorem t4484_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,0,0,4,0,5] [6] [] t4484 = true := by
  decide +kernel
def t4443 : CertTree := (.branch false t10875 [(2,t10876),(3,t10877),(4,t10878),(5,t10879),(6,t10880),(8,t10881)])
theorem t4443_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,0,4,0,6,5] [] [] t4443 = true := by
  dsimp only [t4443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10875_ok,t10876_ok,t10877_ok,t10878_ok,t10879_ok,t10880_ok,t10881_ok]
  decide +kernel
end Pure12L85
