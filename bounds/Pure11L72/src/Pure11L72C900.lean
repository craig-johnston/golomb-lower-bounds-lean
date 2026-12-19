import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228118 : CertTree := (.conflictDup 1 4 7 10)
theorem t228118_ok : checkTreeNode 11 72 16 [2,6,15,1,4,9,11,12,7,3] [] [] t228118 = true := by
  decide +kernel
def t228117 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228117_ok : checkTreeNode 11 72 16 [2,6,0,1,4,9,11,12,7,3] [15] [] t228117 = true := by
  decide +kernel
def t225092 : CertTree := (.branch false t228117 [(2,t228118)])
theorem t225092_ok : checkTreeNode 11 72 15 [2,6,0,1,4,9,11,12,7,3] [] [] t225092 = true := by
  dsimp only [t225092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228117_ok,t228118_ok]
  decide +kernel
def t218486 : CertTree := (.conflictDup 0 4 7 10)
theorem t218486_ok : checkTreeNode 11 72 14 [2,6,13,1,4,11,9,12,7,3] [] [] t218486 = true := by
  decide +kernel
def t218485 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t218485_ok : checkTreeNode 11 72 14 [2,6,0,1,4,11,9,12,7,3] [13] [] t218485 = true := by
  decide +kernel
def t218484 : CertTree := (.advance 3 6 t225092)
theorem t218484_ok : checkTreeNode 11 72 14 [2,6,0,1,4,9,11,12,7,3] [] [] t218484 = true := by
  dsimp only [t218484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225092_ok]
  decide +kernel
def t218483 : CertTree := (.conflictDup 1 3 7 10)
theorem t218483_ok : checkTreeNode 11 72 14 [2,6,13,1,4,10,11,7,9,3] [] [] t218483 = true := by
  decide +kernel
def t218482 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t218482_ok : checkTreeNode 11 72 14 [2,6,0,1,4,10,11,7,9,3] [13] [] t218482 = true := by
  decide +kernel
def t218481 : CertTree := (.conflictDup 1 4 7 9)
theorem t218481_ok : checkTreeNode 11 72 14 [2,6,13,1,4,10,7,11,9,3] [] [] t218481 = true := by
  decide +kernel
def t218480 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t218480_ok : checkTreeNode 11 72 14 [2,6,0,1,4,10,7,11,9,3] [13] [] t218480 = true := by
  decide +kernel
def t204337 : CertTree := (.conflictDup 4 6 7 10)
theorem t204337_ok : checkTreeNode 11 72 13 [2,9,0,1,4,12,8,6,7,3] [] [] t204337 = true := by
  decide +kernel
def t204336 : CertTree := (.conflictDup 2 4 7 9)
theorem t204336_ok : checkTreeNode 11 72 13 [2,9,12,1,4,0,8,6,7,3] [] [] t204336 = true := by
  decide +kernel
def t204335 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204335_ok : checkTreeNode 11 72 13 [2,9,0,1,4,0,8,6,7,3] [12] [] t204335 = true := by
  decide +kernel
def t204334 : CertTree := (.conflictDup 3 6 7 10)
theorem t204334_ok : checkTreeNode 11 72 13 [2,7,0,1,4,12,10,6,8,3] [] [] t204334 = true := by
  decide +kernel
def t204333 : CertTree := (.conflictDup 2 5 7 10)
theorem t204333_ok : checkTreeNode 11 72 13 [2,7,12,1,4,0,10,6,8,3] [] [] t204333 = true := by
  decide +kernel
def t204332 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204332_ok : checkTreeNode 11 72 13 [2,7,0,1,4,0,10,6,8,3] [12] [] t204332 = true := by
  decide +kernel
def t204331 : CertTree := (.conflictDup 5 7 7 10)
theorem t204331_ok : checkTreeNode 11 72 13 [2,9,0,1,4,12,6,8,7,3] [] [] t204331 = true := by
  decide +kernel
def t204330 : CertTree := (.conflictDup 0 4 6 10)
theorem t204330_ok : checkTreeNode 11 72 13 [2,9,12,1,4,0,6,8,7,3] [] [] t204330 = true := by
  decide +kernel
def t204329 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204329_ok : checkTreeNode 11 72 13 [2,9,0,1,4,0,6,8,7,3] [12] [] t204329 = true := by
  decide +kernel
def t204328 : CertTree := (.conflictDup 5 7 7 9)
theorem t204328_ok : checkTreeNode 11 72 13 [2,7,0,1,4,12,6,10,8,3] [] [] t204328 = true := by
  decide +kernel
def t204327 : CertTree := (.conflictDup 0 3 7 10)
theorem t204327_ok : checkTreeNode 11 72 13 [2,7,12,1,4,0,6,10,8,3] [] [] t204327 = true := by
  decide +kernel
def t204326 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204326_ok : checkTreeNode 11 72 13 [2,7,0,1,4,0,6,10,8,3] [12] [] t204326 = true := by
  decide +kernel
def t204325 : CertTree := (.conflictDup 4 7 7 9)
theorem t204325_ok : checkTreeNode 11 72 13 [2,7,0,1,4,10,6,12,8,3] [] [] t204325 = true := by
  decide +kernel
def t204324 : CertTree := (.conflictDup 1 4 4 7)
theorem t204324_ok : checkTreeNode 11 72 13 [2,7,12,1,4,10,6,0,8,3] [] [] t204324 = true := by
  decide +kernel
def t204323 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204323_ok : checkTreeNode 11 72 13 [2,7,0,1,4,10,6,0,8,3] [12] [] t204323 = true := by
  decide +kernel
def t204322 : CertTree := (.conflictDup 4 6 7 9)
theorem t204322_ok : checkTreeNode 11 72 13 [2,6,0,1,4,12,11,9,7,3] [] [] t204322 = true := by
  decide +kernel
def t204321 : CertTree := (.conflictDup 1 4 7 10)
theorem t204321_ok : checkTreeNode 11 72 13 [2,6,12,1,4,0,11,9,7,3] [] [] t204321 = true := by
  decide +kernel
def t204320 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204320_ok : checkTreeNode 11 72 13 [2,6,0,1,4,0,11,9,7,3] [12] [] t204320 = true := by
  decide +kernel
def t204319 : CertTree := (.conflictDup 5 7 7 10)
theorem t204319_ok : checkTreeNode 11 72 13 [2,6,0,1,4,12,9,11,7,3] [] [] t204319 = true := by
  decide +kernel
def t204318 : CertTree := (.conflictDup 0 4 7 10)
theorem t204318_ok : checkTreeNode 11 72 13 [2,6,12,1,4,0,9,11,7,3] [] [] t204318 = true := by
  decide +kernel
def t204317 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204317_ok : checkTreeNode 11 72 13 [2,6,0,1,4,0,9,11,7,3] [12] [] t204317 = true := by
  decide +kernel
def t204316 : CertTree := (.branch false t218485 [(2,t218486)])
theorem t204316_ok : checkTreeNode 11 72 13 [2,6,0,1,4,11,9,12,7,3] [] [] t204316 = true := by
  dsimp only [t204316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218485_ok,t218486_ok]
  decide +kernel
def t204315 : CertTree := (.conflictDup 0 3 5 7)
theorem t204315_ok : checkTreeNode 11 72 13 [2,6,12,1,4,11,9,0,7,3] [] [] t204315 = true := by
  decide +kernel
def t204314 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t204314_ok : checkTreeNode 11 72 13 [2,6,0,1,4,11,9,0,7,3] [12] [] t204314 = true := by
  decide +kernel
def t204313 : CertTree := (.conflictDup 5 7 7 10)
theorem t204313_ok : checkTreeNode 11 72 13 [2,6,0,1,4,9,12,11,7,3] [] [] t204313 = true := by
  decide +kernel
def t204312 : CertTree := (.conflictDup 0 4 7 10)
theorem t204312_ok : checkTreeNode 11 72 13 [2,6,12,1,4,9,0,11,7,3] [] [] t204312 = true := by
  decide +kernel
def t204311 : CertTree := (.dual 1 [(1,p 0x739c2106)] [])
theorem t204311_ok : checkTreeNode 11 72 13 [2,6,0,1,4,9,0,11,7,3] [12] [] t204311 = true := by
  decide +kernel
def t204310 : CertTree := (.advance 4 6 t218484)
theorem t204310_ok : checkTreeNode 11 72 13 [2,6,0,1,4,9,11,12,7,3] [] [] t204310 = true := by
  dsimp only [t204310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218484_ok]
  decide +kernel
def t204309 : CertTree := (.conflictDup 0 3 5 7)
theorem t204309_ok : checkTreeNode 11 72 13 [2,6,12,1,4,9,11,0,7,3] [] [] t204309 = true := by
  decide +kernel
def t204308 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t204308_ok : checkTreeNode 11 72 13 [2,6,0,1,4,9,11,0,7,3] [12] [] t204308 = true := by
  decide +kernel
def t204307 : CertTree := (.branch false t218482 [(2,t218483)])
theorem t204307_ok : checkTreeNode 11 72 13 [2,6,0,1,4,10,11,7,9,3] [] [] t204307 = true := by
  dsimp only [t204307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218482_ok,t218483_ok]
  decide +kernel
def t204306 : CertTree := (.branch false t218480 [(2,t218481)])
theorem t204306_ok : checkTreeNode 11 72 13 [2,6,0,1,4,10,7,11,9,3] [] [] t204306 = true := by
  dsimp only [t204306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218480_ok,t218481_ok]
  decide +kernel
def t178867 : CertTree := (.branch false t204335 [(2,t204336),(5,t204337)])
theorem t178867_ok : checkTreeNode 11 72 12 [2,9,0,1,4,0,8,6,7,3] [] [] t178867 = true := by
  dsimp only [t178867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204335_ok,t204336_ok,t204337_ok]
  decide +kernel
def t178866 : CertTree := (.conflictDup 5 7 7 10)
theorem t178866_ok : checkTreeNode 11 72 12 [2,8,0,1,4,11,7,6,9,3] [] [] t178866 = true := by
  decide +kernel
def t178865 : CertTree := (.conflictDup 2 4 8 10)
theorem t178865_ok : checkTreeNode 11 72 12 [2,8,11,1,4,0,7,6,9,3] [] [] t178865 = true := by
  decide +kernel
def t178864 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t178864_ok : checkTreeNode 11 72 12 [2,8,0,1,4,0,7,6,9,3] [11] [] t178864 = true := by
  decide +kernel
def t178863 : CertTree := (.branch false t204332 [(2,t204333),(5,t204334)])
theorem t178863_ok : checkTreeNode 11 72 12 [2,7,0,1,4,0,10,6,8,3] [] [] t178863 = true := by
  dsimp only [t178863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204332_ok,t204333_ok,t204334_ok]
  decide +kernel
def t178862 : CertTree := (.conflictDup 5 7 7 10)
theorem t178862_ok : checkTreeNode 11 72 12 [2,7,0,1,4,11,8,6,10,3] [] [] t178862 = true := by
  decide +kernel
def t178861 : CertTree := (.conflictDup 1 4 7 10)
theorem t178861_ok : checkTreeNode 11 72 12 [2,7,11,1,4,0,8,6,10,3] [] [] t178861 = true := by
  decide +kernel
def t178860 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t178860_ok : checkTreeNode 11 72 12 [2,7,0,1,4,0,8,6,10,3] [11] [] t178860 = true := by
  decide +kernel
def t178859 : CertTree := (.branch false t204329 [(2,t204330),(5,t204331)])
theorem t178859_ok : checkTreeNode 11 72 12 [2,9,0,1,4,0,6,8,7,3] [] [] t178859 = true := by
  dsimp only [t178859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204329_ok,t204330_ok,t204331_ok]
  decide +kernel
def t178858 : CertTree := (.conflictDup 3 6 7 9)
theorem t178858_ok : checkTreeNode 11 72 12 [2,8,0,1,4,11,6,7,9,3] [] [] t178858 = true := by
  decide +kernel
def t178857 : CertTree := (.conflictDup 2 4 8 10)
theorem t178857_ok : checkTreeNode 11 72 12 [2,8,11,1,4,0,6,7,9,3] [] [] t178857 = true := by
  decide +kernel
def t178856 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t178856_ok : checkTreeNode 11 72 12 [2,8,0,1,4,0,6,7,9,3] [11] [] t178856 = true := by
  decide +kernel
def t178855 : CertTree := (.branch false t204326 [(2,t204327),(5,t204328)])
theorem t178855_ok : checkTreeNode 11 72 12 [2,7,0,1,4,0,6,10,8,3] [] [] t178855 = true := by
  dsimp only [t178855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204326_ok,t204327_ok,t204328_ok]
  decide +kernel
def t178854 : CertTree := (.branch false t204323 [(2,t204324),(7,t204325)])
theorem t178854_ok : checkTreeNode 11 72 12 [2,7,0,1,4,10,6,0,8,3] [] [] t178854 = true := by
  dsimp only [t178854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204323_ok,t204324_ok,t204325_ok]
  decide +kernel
def t178853 : CertTree := (.conflictDup 4 7 7 10)
theorem t178853_ok : checkTreeNode 11 72 12 [2,7,0,1,4,11,6,8,10,3] [] [] t178853 = true := by
  decide +kernel
def t178852 : CertTree := (.conflictDup 0 4 7 10)
theorem t178852_ok : checkTreeNode 11 72 12 [2,7,11,1,4,0,6,8,10,3] [] [] t178852 = true := by
  decide +kernel
def t178851 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t178851_ok : checkTreeNode 11 72 12 [2,7,0,1,4,0,6,8,10,3] [11] [] t178851 = true := by
  decide +kernel
def t178850 : CertTree := (.branch false t204320 [(2,t204321),(5,t204322)])
theorem t178850_ok : checkTreeNode 11 72 12 [2,6,0,1,4,0,11,9,7,3] [] [] t178850 = true := by
  dsimp only [t178850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204320_ok,t204321_ok,t204322_ok]
  decide +kernel
def t178849 : CertTree := (.conflictDup 3 6 7 9)
theorem t178849_ok : checkTreeNode 11 72 12 [2,6,0,1,4,11,0,9,7,3] [] [] t178849 = true := by
  decide +kernel
def t178848 : CertTree := (.conflictDup 0 3 7 10)
theorem t178848_ok : checkTreeNode 11 72 12 [2,6,11,1,4,0,0,9,7,3] [] [] t178848 = true := by
  decide +kernel
def t178847 : CertTree := (.dual 16 [(1,p 0x153c631431882c518828c2),(1,p 0x113c631431882c418820c2),(8,p 0x1e318c)] [])
theorem t178847_ok : checkTreeNode 11 72 12 [2,6,0,1,4,0,0,9,7,3] [11] [] t178847 = true := by
  decide +kernel
def t178846 : CertTree := (.branch false t204317 [(2,t204318),(5,t204319)])
theorem t178846_ok : checkTreeNode 11 72 12 [2,6,0,1,4,0,9,11,7,3] [] [] t178846 = true := by
  dsimp only [t178846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204317_ok,t204318_ok,t204319_ok]
  decide +kernel
def t178845 : CertTree := (.branch false t204314 [(2,t204315),(7,t204316)])
theorem t178845_ok : checkTreeNode 11 72 12 [2,6,0,1,4,11,9,0,7,3] [] [] t178845 = true := by
  dsimp only [t178845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204314_ok,t204315_ok,t204316_ok]
  decide +kernel
def t178844 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t178844_ok : checkTreeNode 11 72 12 [2,6,11,1,4,0,9,0,7,3] [] [] t178844 = true := by
  decide +kernel
def t178843 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t178843_ok : checkTreeNode 11 72 12 [2,6,0,1,4,0,9,0,7,3] [11] [] t178843 = true := by
  decide +kernel
def t178842 : CertTree := (.branch false t204311 [(2,t204312),(6,t204313)])
theorem t178842_ok : checkTreeNode 11 72 12 [2,6,0,1,4,9,0,11,7,3] [] [] t178842 = true := by
  dsimp only [t178842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204311_ok,t204312_ok,t204313_ok]
  decide +kernel
def t178841 : CertTree := (.branch false t204308 [(2,t204309),(7,t204310)])
theorem t178841_ok : checkTreeNode 11 72 12 [2,6,0,1,4,9,11,0,7,3] [] [] t178841 = true := by
  dsimp only [t178841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204308_ok,t204309_ok,t204310_ok]
  decide +kernel
def t178840 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t178840_ok : checkTreeNode 11 72 12 [2,6,11,1,4,9,0,0,7,3] [] [] t178840 = true := by
  decide +kernel
def t178839 : CertTree := (.dual 10002 [(370,p 0x2aa92730839441c834618830c2),(618,p 0x2aa90730739439c82c518828c2),(308,p 0x2639ce),(679,p 0x2239ce),(679,p 0x4210)] [])
theorem t178839_ok : checkTreeNode 11 72 12 [2,6,0,1,4,9,0,0,7,3] [11] [] t178839 = true := by
  decide +kernel
def t178838 : CertTree := (.conflictDup 3 6 7 9)
theorem t178838_ok : checkTreeNode 11 72 12 [2,6,0,1,4,11,10,7,9,3] [] [] t178838 = true := by
  decide +kernel
def t178837 : CertTree := (.conflictDup 2 4 8 10)
theorem t178837_ok : checkTreeNode 11 72 12 [2,6,11,1,4,0,10,7,9,3] [] [] t178837 = true := by
  decide +kernel
def t178836 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t178836_ok : checkTreeNode 11 72 12 [2,6,0,1,4,0,10,7,9,3] [11] [] t178836 = true := by
  decide +kernel
def t178835 : CertTree := (.advance 8 10 t204307)
theorem t178835_ok : checkTreeNode 11 72 12 [2,6,0,1,4,10,11,7,9,3] [] [] t178835 = true := by
  dsimp only [t178835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204307_ok]
  decide +kernel
def t178834 : CertTree := (.conflictDup 2 4 8 10)
theorem t178834_ok : checkTreeNode 11 72 12 [2,6,11,1,4,10,0,7,9,3] [] [] t178834 = true := by
  decide +kernel
def t178833 : CertTree := (.dual 13 [(1,p 0xa94730939441c834618830c2)] [])
theorem t178833_ok : checkTreeNode 11 72 12 [2,6,0,1,4,10,0,7,9,3] [11] [] t178833 = true := by
  decide +kernel
def t178832 : CertTree := (.conflictDup 5 7 7 10)
theorem t178832_ok : checkTreeNode 11 72 12 [2,6,0,1,4,11,9,7,10,3] [] [] t178832 = true := by
  decide +kernel
def t178831 : CertTree := (.conflictDup 0 4 7 10)
theorem t178831_ok : checkTreeNode 11 72 12 [2,6,11,1,4,0,9,7,10,3] [] [] t178831 = true := by
  decide +kernel
def t178830 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t178830_ok : checkTreeNode 11 72 12 [2,6,0,1,4,0,9,7,10,3] [11] [] t178830 = true := by
  decide +kernel
def t178829 : CertTree := (.conflictDup 4 7 7 10)
theorem t178829_ok : checkTreeNode 11 72 12 [2,6,0,1,4,11,7,10,9,3] [] [] t178829 = true := by
  decide +kernel
def t178828 : CertTree := (.conflictDup 2 4 8 10)
theorem t178828_ok : checkTreeNode 11 72 12 [2,6,11,1,4,0,7,10,9,3] [] [] t178828 = true := by
  decide +kernel
def t178827 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t178827_ok : checkTreeNode 11 72 12 [2,6,0,1,4,0,7,10,9,3] [11] [] t178827 = true := by
  decide +kernel
def t178826 : CertTree := (.advance 8 10 t204306)
theorem t178826_ok : checkTreeNode 11 72 12 [2,6,0,1,4,10,7,11,9,3] [] [] t178826 = true := by
  dsimp only [t178826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204306_ok]
  decide +kernel
def t178825 : CertTree := (.conflictDup 2 4 8 10)
theorem t178825_ok : checkTreeNode 11 72 12 [2,6,11,1,4,10,7,0,9,3] [] [] t178825 = true := by
  decide +kernel
def t178824 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t178824_ok : checkTreeNode 11 72 12 [2,6,0,1,4,10,7,0,9,3] [11] [] t178824 = true := by
  decide +kernel
def t178823 : CertTree := (.conflictDup 4 7 7 10)
theorem t178823_ok : checkTreeNode 11 72 12 [2,6,0,1,4,11,7,9,10,3] [] [] t178823 = true := by
  decide +kernel
def t178822 : CertTree := (.conflictDup 1 5 7 10)
theorem t178822_ok : checkTreeNode 11 72 12 [2,6,11,1,4,0,7,9,10,3] [] [] t178822 = true := by
  decide +kernel
def t178821 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t178821_ok : checkTreeNode 11 72 12 [2,6,0,1,4,0,7,9,10,3] [11] [] t178821 = true := by
  decide +kernel
def t145017 : CertTree := (.advance 0 2 t178867)
theorem t145017_ok : checkTreeNode 11 72 11 [2,9,0,1,4,0,8,6,7,3] [] [] t145017 = true := by
  dsimp only [t145017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178867_ok]
  decide +kernel
def t145016 : CertTree := (.branch false t178864 [(2,t178865),(5,t178866)])
theorem t145016_ok : checkTreeNode 11 72 11 [2,8,0,1,4,0,7,6,9,3] [] [] t145016 = true := by
  dsimp only [t145016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178864_ok,t178865_ok,t178866_ok]
  decide +kernel
def t145015 : CertTree := (.advance 8 10 t178863)
theorem t145015_ok : checkTreeNode 11 72 11 [2,7,0,1,4,0,10,6,8,3] [] [] t145015 = true := by
  dsimp only [t145015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178863_ok]
  decide +kernel
def t145014 : CertTree := (.conflictDup 4 6 7 9)
theorem t145014_ok : checkTreeNode 11 72 11 [2,7,0,1,4,10,0,6,8,3] [] [] t145014 = true := by
  decide +kernel
def t145013 : CertTree := (.conflictDup 2 4 8 10)
theorem t145013_ok : checkTreeNode 11 72 11 [2,7,10,1,4,0,0,6,8,3] [] [] t145013 = true := by
  decide +kernel
def t145012 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t145012_ok : checkTreeNode 11 72 11 [2,7,0,1,4,0,0,6,8,3] [10] [] t145012 = true := by
  decide +kernel
def t145011 : CertTree := (.branch false t178860 [(2,t178861),(5,t178862)])
theorem t145011_ok : checkTreeNode 11 72 11 [2,7,0,1,4,0,8,6,10,3] [] [] t145011 = true := by
  dsimp only [t145011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178860_ok,t178861_ok,t178862_ok]
  decide +kernel
def t145010 : CertTree := (.conflictDup 4 6 6 8)
theorem t145010_ok : checkTreeNode 11 72 11 [2,7,0,1,4,10,8,6,0,3] [] [] t145010 = true := by
  decide +kernel
def t145009 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t145009_ok : checkTreeNode 11 72 11 [2,7,10,1,4,0,8,6,0,3] [] [] t145009 = true := by
  decide +kernel
def t145008 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t145008_ok : checkTreeNode 11 72 11 [2,7,0,1,4,0,8,6,0,3] [10] [] t145008 = true := by
  decide +kernel
def t145007 : CertTree := (.conflictDup 3 6 8 10)
theorem t145007_ok : checkTreeNode 11 72 11 [2,7,0,1,4,8,0,6,10,3] [] [] t145007 = true := by
  decide +kernel
def t145006 : CertTree := (.dual 10 [(1,p 0x54a4a0524e34518828c2)] [])
theorem t145006_ok : checkTreeNode 11 72 11 [2,7,0,1,4,8,10,6,0,3] [] [] t145006 = true := by
  decide +kernel
def t145005 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t145005_ok : checkTreeNode 11 72 11 [2,7,10,1,4,8,0,6,0,3] [] [] t145005 = true := by
  decide +kernel
def t145004 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t145004_ok : checkTreeNode 11 72 11 [2,7,0,1,4,8,0,6,0,3] [10] [] t145004 = true := by
  decide +kernel
def t145003 : CertTree := (.advance 0 2 t178859)
theorem t145003_ok : checkTreeNode 11 72 11 [2,9,0,1,4,0,6,8,7,3] [] [] t145003 = true := by
  dsimp only [t145003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178859_ok]
  decide +kernel
def t145002 : CertTree := (.branch false t178856 [(2,t178857),(5,t178858)])
theorem t145002_ok : checkTreeNode 11 72 11 [2,8,0,1,4,0,6,7,9,3] [] [] t145002 = true := by
  dsimp only [t145002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178856_ok,t178857_ok,t178858_ok]
  decide +kernel
def t145001 : CertTree := (.advance 8 10 t178855)
theorem t145001_ok : checkTreeNode 11 72 11 [2,7,0,1,4,0,6,10,8,3] [] [] t145001 = true := by
  dsimp only [t145001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178855_ok]
  decide +kernel
def t145000 : CertTree := (.advance 8 10 t178854)
theorem t145000_ok : checkTreeNode 11 72 11 [2,7,0,1,4,10,6,0,8,3] [] [] t145000 = true := by
  dsimp only [t145000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178854_ok]
  decide +kernel
def t144999 : CertTree := (.conflictDup 2 4 8 10)
theorem t144999_ok : checkTreeNode 11 72 11 [2,7,10,1,4,0,6,0,8,3] [] [] t144999 = true := by
  decide +kernel
def t144998 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t144998_ok : checkTreeNode 11 72 11 [2,7,0,1,4,0,6,0,8,3] [10] [] t144998 = true := by
  decide +kernel
def t144997 : CertTree := (.branch false t178851 [(2,t178852),(5,t178853)])
theorem t144997_ok : checkTreeNode 11 72 11 [2,7,0,1,4,0,6,8,10,3] [] [] t144997 = true := by
  dsimp only [t144997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178851_ok,t178852_ok,t178853_ok]
  decide +kernel
def t144996 : CertTree := (.conflictDup 4 6 6 8)
theorem t144996_ok : checkTreeNode 11 72 11 [2,7,0,1,4,10,6,8,0,3] [] [] t144996 = true := by
  decide +kernel
def t144995 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t144995_ok : checkTreeNode 11 72 11 [2,7,10,1,4,0,6,8,0,3] [] [] t144995 = true := by
  decide +kernel
def t144994 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t144994_ok : checkTreeNode 11 72 11 [2,7,0,1,4,0,6,8,0,3] [10] [] t144994 = true := by
  decide +kernel
def t144993 : CertTree := (.branch false t178847 [(2,t178848),(5,t178849),(6,t178850)])
theorem t144993_ok : checkTreeNode 11 72 11 [2,6,0,1,4,0,0,9,7,3] [] [] t144993 = true := by
  dsimp only [t144993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178847_ok,t178848_ok,t178849_ok,t178850_ok]
  decide +kernel
def t144992 : CertTree := (.branch false t178843 [(2,t178844),(5,t178845),(7,t178846)])
theorem t144992_ok : checkTreeNode 11 72 11 [2,6,0,1,4,0,9,0,7,3] [] [] t144992 = true := by
  dsimp only [t144992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178843_ok,t178844_ok,t178845_ok,t178846_ok]
  decide +kernel
def t144991 : CertTree := (.branch false t178839 [(2,t178840),(6,t178841),(7,t178842)])
theorem t144991_ok : checkTreeNode 11 72 11 [2,6,0,1,4,9,0,0,7,3] [] [] t144991 = true := by
  dsimp only [t144991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178839_ok,t178840_ok,t178841_ok,t178842_ok]
  decide +kernel
def t144990 : CertTree := (.branch false t178836 [(2,t178837),(5,t178838)])
theorem t144990_ok : checkTreeNode 11 72 11 [2,6,0,1,4,0,10,7,9,3] [] [] t144990 = true := by
  dsimp only [t144990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178836_ok,t178837_ok,t178838_ok]
  decide +kernel
def t144989 : CertTree := (.branch false t178833 [(2,t178834),(6,t178835)])
theorem t144989_ok : checkTreeNode 11 72 11 [2,6,0,1,4,10,0,7,9,3] [] [] t144989 = true := by
  dsimp only [t144989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178833_ok,t178834_ok,t178835_ok]
  decide +kernel
def t144988 : CertTree := (.conflictDup 0 4 7 10)
theorem t144988_ok : checkTreeNode 11 72 11 [2,6,10,1,4,0,0,7,9,3] [] [] t144988 = true := by
  decide +kernel
def t144987 : CertTree := (.dual 10002 [(370,p 0x154c8314418834618830c2),(618,p 0x1544731439882c518828c2),(61,p 0xf3463143188),(679,p 0x1e318c),(247,p 0x39ce)] [])
theorem t144987_ok : checkTreeNode 11 72 11 [2,6,0,1,4,0,0,7,9,3] [10] [] t144987 = true := by
  decide +kernel
def t144986 : CertTree := (.branch false t178830 [(2,t178831),(5,t178832)])
theorem t144986_ok : checkTreeNode 11 72 11 [2,6,0,1,4,0,9,7,10,3] [] [] t144986 = true := by
  dsimp only [t144986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178830_ok,t178831_ok,t178832_ok]
  decide +kernel
def t144985 : CertTree := (.dual 10 [(1,p 0x54a4a0524e34518828c2)] [])
theorem t144985_ok : checkTreeNode 11 72 11 [2,6,0,1,4,10,9,7,0,3] [] [] t144985 = true := by
  decide +kernel
def t144984 : CertTree := (.conflictDup 1 3 6 8)
theorem t144984_ok : checkTreeNode 11 72 11 [2,6,10,1,4,0,9,7,0,3] [] [] t144984 = true := by
  decide +kernel
def t144983 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t144983_ok : checkTreeNode 11 72 11 [2,6,0,1,4,0,9,7,0,3] [10] [] t144983 = true := by
  decide +kernel
def t144982 : CertTree := (.conflictDup 4 6 8 10)
theorem t144982_ok : checkTreeNode 11 72 11 [2,6,0,1,4,9,0,7,10,3] [] [] t144982 = true := by
  decide +kernel
def t144981 : CertTree := (.dual 10 [(1,p 0x54a4a0524e34518828c2)] [])
theorem t144981_ok : checkTreeNode 11 72 11 [2,6,0,1,4,9,10,7,0,3] [] [] t144981 = true := by
  decide +kernel
def t144980 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t144980_ok : checkTreeNode 11 72 11 [2,6,10,1,4,9,0,7,0,3] [] [] t144980 = true := by
  decide +kernel
def t144979 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t144979_ok : checkTreeNode 11 72 11 [2,6,0,1,4,9,0,7,0,3] [10] [] t144979 = true := by
  decide +kernel
def t144978 : CertTree := (.branch false t178827 [(2,t178828),(5,t178829)])
theorem t144978_ok : checkTreeNode 11 72 11 [2,6,0,1,4,0,7,10,9,3] [] [] t144978 = true := by
  dsimp only [t144978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178827_ok,t178828_ok,t178829_ok]
  decide +kernel
def t144977 : CertTree := (.branch false t178824 [(2,t178825),(7,t178826)])
theorem t144977_ok : checkTreeNode 11 72 11 [2,6,0,1,4,10,7,0,9,3] [] [] t144977 = true := by
  dsimp only [t144977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178824_ok,t178825_ok,t178826_ok]
  decide +kernel
def t144976 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t144976_ok : checkTreeNode 11 72 11 [2,6,10,1,4,0,7,0,9,3] [] [] t144976 = true := by
  decide +kernel
def t144975 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t144975_ok : checkTreeNode 11 72 11 [2,6,0,1,4,0,7,0,9,3] [10] [] t144975 = true := by
  decide +kernel
def t144974 : CertTree := (.branch false t178821 [(2,t178822),(5,t178823)])
theorem t144974_ok : checkTreeNode 11 72 11 [2,6,0,1,4,0,7,9,10,3] [] [] t144974 = true := by
  dsimp only [t144974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178821_ok,t178822_ok,t178823_ok]
  decide +kernel
def t144973 : CertTree := (.dual 10 [(1,p 0x54a4a0524e34518828c2)] [])
theorem t144973_ok : checkTreeNode 11 72 11 [2,6,0,1,4,10,7,9,0,3] [] [] t144973 = true := by
  decide +kernel
def t144972 : CertTree := (.conflictDup 1 3 6 8)
theorem t144972_ok : checkTreeNode 11 72 11 [2,6,10,1,4,0,7,9,0,3] [] [] t144972 = true := by
  decide +kernel
def t144971 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e548314398834518828c2),(1053,p 0x54a4a0524e44731431882c418820c2),(789,p 0xa4a4318c)] [])
theorem t144971_ok : checkTreeNode 11 72 11 [2,6,0,1,4,0,7,9,0,3] [10] [] t144971 = true := by
  decide +kernel
def t105767 : CertTree := (.conflictDup 4 6 7 9)
theorem t105767_ok : checkTreeNode 11 72 10 [2,0,0,1,4,9,8,6,7,3] [] [] t105767 = true := by
  decide +kernel
def t105766 : CertTree := (.conflictDup 2 4 8 10)
theorem t105766_ok : checkTreeNode 11 72 10 [2,0,9,1,4,0,8,6,7,3] [] [] t105766 = true := by
  decide +kernel
def t105765 : CertTree := (.advance 8 10 t145017)
theorem t105765_ok : checkTreeNode 11 72 10 [2,9,0,1,4,0,8,6,7,3] [] [] t105765 = true := by
  dsimp only [t105765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145017_ok]
  decide +kernel
def t105764 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t105764_ok : checkTreeNode 11 72 10 [2,0,0,1,4,0,8,6,7,3] [9] [] t105764 = true := by
  decide +kernel
def t105763 : CertTree := (.conflictDup 3 6 7 9)
theorem t105763_ok : checkTreeNode 11 72 10 [2,0,0,1,4,9,7,6,8,3] [] [] t105763 = true := by
  decide +kernel
def t105762 : CertTree := (.conflictDup 2 5 7 9)
theorem t105762_ok : checkTreeNode 11 72 10 [2,0,9,1,4,0,7,6,8,3] [] [] t105762 = true := by
  decide +kernel
def t105761 : CertTree := (.conflictDup 0 2 8 10)
theorem t105761_ok : checkTreeNode 11 72 10 [2,9,0,1,4,0,7,6,8,3] [] [] t105761 = true := by
  decide +kernel
def t105760 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t105760_ok : checkTreeNode 11 72 10 [2,0,0,1,4,0,7,6,8,3] [9] [] t105760 = true := by
  decide +kernel
def t105759 : CertTree := (.advance 0 2 t145016)
theorem t105759_ok : checkTreeNode 11 72 10 [2,8,0,1,4,0,7,6,9,3] [] [] t105759 = true := by
  dsimp only [t105759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145016_ok]
  decide +kernel
def t105758 : CertTree := (.conflictDup 4 6 6 8)
theorem t105758_ok : checkTreeNode 11 72 10 [2,8,0,1,4,9,7,6,0,3] [] [] t105758 = true := by
  decide +kernel
def t105757 : CertTree := (.conflictDup 0 2 2 4)
theorem t105757_ok : checkTreeNode 11 72 10 [2,8,9,1,4,0,7,6,0,3] [] [] t105757 = true := by
  decide +kernel
def t105756 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t105756_ok : checkTreeNode 11 72 10 [2,8,0,1,4,0,7,6,0,3] [9] [] t105756 = true := by
  decide +kernel
def t105755 : CertTree := (.conflictDup 3 6 8 10)
theorem t105755_ok : checkTreeNode 11 72 10 [2,8,0,1,4,7,0,6,9,3] [] [] t105755 = true := by
  decide +kernel
def t105754 : CertTree := (.dual 9998 [(833,p 0x54a4a0524e34618830c2),(2500,p 0x5252)] [])
theorem t105754_ok : checkTreeNode 11 72 10 [2,8,0,1,4,7,9,6,0,3] [] [] t105754 = true := by
  decide +kernel
def t105753 : CertTree := (.conflictDup 0 2 2 4)
theorem t105753_ok : checkTreeNode 11 72 10 [2,8,9,1,4,7,0,6,0,3] [] [] t105753 = true := by
  decide +kernel
def t105752 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t105752_ok : checkTreeNode 11 72 10 [2,8,0,1,4,7,0,6,0,3] [9] [] t105752 = true := by
  decide +kernel
def t105751 : CertTree := (.branch false t145012 [(2,t145013),(5,t145014),(6,t145015)])
theorem t105751_ok : checkTreeNode 11 72 10 [2,7,0,1,4,0,0,6,8,3] [] [] t105751 = true := by
  dsimp only [t105751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145012_ok,t145013_ok,t145014_ok,t145015_ok]
  decide +kernel
def t105750 : CertTree := (.branch false t145008 [(2,t145009),(5,t145010),(8,t145011)])
theorem t105750_ok : checkTreeNode 11 72 10 [2,7,0,1,4,0,8,6,0,3] [] [] t105750 = true := by
  dsimp only [t105750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145008_ok,t145009_ok,t145010_ok,t145011_ok]
  decide +kernel
def t105749 : CertTree := (.branch false t145004 [(2,t145005),(6,t145006),(8,t145007)])
theorem t105749_ok : checkTreeNode 11 72 10 [2,7,0,1,4,8,0,6,0,3] [] [] t105749 = true := by
  dsimp only [t105749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145004_ok,t145005_ok,t145006_ok,t145007_ok]
  decide +kernel
def t105748 : CertTree := (.conflictDup 5 7 7 9)
theorem t105748_ok : checkTreeNode 11 72 10 [2,0,0,1,4,9,6,8,7,3] [] [] t105748 = true := by
  decide +kernel
def t105747 : CertTree := (.conflictDup 2 4 8 10)
theorem t105747_ok : checkTreeNode 11 72 10 [2,0,9,1,4,0,6,8,7,3] [] [] t105747 = true := by
  decide +kernel
def t105746 : CertTree := (.advance 8 10 t145003)
theorem t105746_ok : checkTreeNode 11 72 10 [2,9,0,1,4,0,6,8,7,3] [] [] t105746 = true := by
  dsimp only [t105746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145003_ok]
  decide +kernel
def t105745 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t105745_ok : checkTreeNode 11 72 10 [2,0,0,1,4,0,6,8,7,3] [9] [] t105745 = true := by
  decide +kernel
def t105744 : CertTree := (.conflictDup 5 7 7 9)
theorem t105744_ok : checkTreeNode 11 72 10 [2,0,0,1,4,9,6,7,8,3] [] [] t105744 = true := by
  decide +kernel
def t105743 : CertTree := (.dual 8 [(1,p 0x447314398818c3162882)] [])
theorem t105743_ok : checkTreeNode 11 72 10 [2,0,9,1,4,0,6,7,8,3] [] [] t105743 = true := by
  decide +kernel
def t105742 : CertTree := (.conflictDup 0 2 8 10)
theorem t105742_ok : checkTreeNode 11 72 10 [2,9,0,1,4,0,6,7,8,3] [] [] t105742 = true := by
  decide +kernel
def t105741 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t105741_ok : checkTreeNode 11 72 10 [2,0,0,1,4,0,6,7,8,3] [9] [] t105741 = true := by
  decide +kernel
def t105740 : CertTree := (.advance 0 2 t145002)
theorem t105740_ok : checkTreeNode 11 72 10 [2,8,0,1,4,0,6,7,9,3] [] [] t105740 = true := by
  dsimp only [t105740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145002_ok]
  decide +kernel
def t105739 : CertTree := (.conflictDup 4 6 6 8)
theorem t105739_ok : checkTreeNode 11 72 10 [2,8,0,1,4,9,6,7,0,3] [] [] t105739 = true := by
  decide +kernel
def t105738 : CertTree := (.conflictDup 0 2 2 4)
theorem t105738_ok : checkTreeNode 11 72 10 [2,8,9,1,4,0,6,7,0,3] [] [] t105738 = true := by
  decide +kernel
def t105737 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t105737_ok : checkTreeNode 11 72 10 [2,8,0,1,4,0,6,7,0,3] [9] [] t105737 = true := by
  decide +kernel
def t105736 : CertTree := (.branch false t144998 [(2,t144999),(5,t145000),(7,t145001)])
theorem t105736_ok : checkTreeNode 11 72 10 [2,7,0,1,4,0,6,0,8,3] [] [] t105736 = true := by
  dsimp only [t105736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144998_ok,t144999_ok,t145000_ok,t145001_ok]
  decide +kernel
def t105735 : CertTree := (.branch false t144994 [(2,t144995),(5,t144996),(8,t144997)])
theorem t105735_ok : checkTreeNode 11 72 10 [2,7,0,1,4,0,6,8,0,3] [] [] t105735 = true := by
  dsimp only [t105735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144994_ok,t144995_ok,t144996_ok,t144997_ok]
  decide +kernel
def t105734 : CertTree := (.advance 8 10 t144993)
theorem t105734_ok : checkTreeNode 11 72 10 [2,6,0,1,4,0,0,9,7,3] [] [] t105734 = true := by
  dsimp only [t105734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144993_ok]
  decide +kernel
def t105733 : CertTree := (.advance 8 10 t144992)
theorem t105733_ok : checkTreeNode 11 72 10 [2,6,0,1,4,0,9,0,7,3] [] [] t105733 = true := by
  dsimp only [t105733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144992_ok]
  decide +kernel
def t105732 : CertTree := (.advance 8 10 t144991)
theorem t105732_ok : checkTreeNode 11 72 10 [2,6,0,1,4,9,0,0,7,3] [] [] t105732 = true := by
  dsimp only [t105732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144991_ok]
  decide +kernel
def t105731 : CertTree := (.conflictDup 2 4 8 10)
theorem t105731_ok : checkTreeNode 11 72 10 [2,6,9,1,4,0,0,0,7,3] [] [] t105731 = true := by
  decide +kernel
def t105730 : CertTree := (.dual 10001 [(556,p 0x55544731431882c518828c2),(555,p 0x5513c731431882c518828c2),(3889,p 0x89e318c)] [])
theorem t105730_ok : checkTreeNode 11 72 10 [2,6,0,1,4,0,0,0,7,3] [9] [] t105730 = true := by
  decide +kernel
def t105729 : CertTree := (.branch false t144987 [(2,t144988),(5,t144989),(6,t144990)])
theorem t105729_ok : checkTreeNode 11 72 10 [2,6,0,1,4,0,0,7,9,3] [] [] t105729 = true := by
  dsimp only [t105729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144987_ok,t144988_ok,t144989_ok,t144990_ok]
  decide +kernel
def t105728 : CertTree := (.branch false t144983 [(2,t144984),(5,t144985),(8,t144986)])
theorem t105728_ok : checkTreeNode 11 72 10 [2,6,0,1,4,0,9,7,0,3] [] [] t105728 = true := by
  dsimp only [t105728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144983_ok,t144984_ok,t144985_ok,t144986_ok]
  decide +kernel
def t105727 : CertTree := (.branch false t144979 [(2,t144980),(6,t144981),(8,t144982)])
theorem t105727_ok : checkTreeNode 11 72 10 [2,6,0,1,4,9,0,7,0,3] [] [] t105727 = true := by
  dsimp only [t105727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144979_ok,t144980_ok,t144981_ok,t144982_ok]
  decide +kernel
def t105726 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t105726_ok : checkTreeNode 11 72 10 [2,6,9,1,4,0,0,7,0,3] [] [] t105726 = true := by
  decide +kernel
def t105725 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t105725_ok : checkTreeNode 11 72 10 [2,6,0,1,4,0,0,7,0,3] [9] [] t105725 = true := by
  decide +kernel
def t105724 : CertTree := (.branch false t144975 [(2,t144976),(5,t144977),(7,t144978)])
theorem t105724_ok : checkTreeNode 11 72 10 [2,6,0,1,4,0,7,0,9,3] [] [] t105724 = true := by
  dsimp only [t105724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144975_ok,t144976_ok,t144977_ok,t144978_ok]
  decide +kernel
def t105723 : CertTree := (.branch false t144971 [(2,t144972),(5,t144973),(8,t144974)])
theorem t105723_ok : checkTreeNode 11 72 10 [2,6,0,1,4,0,7,9,0,3] [] [] t105723 = true := by
  dsimp only [t105723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t144971_ok,t144972_ok,t144973_ok,t144974_ok]
  decide +kernel
def t105722 : CertTree := (.dual 10 [(1,p 0x5552907108308414420834518828c2),(1,p 0x264210)] [])
theorem t105722_ok : checkTreeNode 11 72 10 [2,6,0,1,4,9,7,0,0,3] [] [] t105722 = true := by
  decide +kernel
def t105721 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t105721_ok : checkTreeNode 11 72 10 [2,6,9,1,4,0,7,0,0,3] [] [] t105721 = true := by
  decide +kernel
def t105720 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t105720_ok : checkTreeNode 11 72 10 [2,6,0,1,4,0,7,0,0,3] [9] [] t105720 = true := by
  decide +kernel
def t66617 : CertTree := (.branch false t105764 [(1,t105765),(2,t105766),(5,t105767)])
theorem t66617_ok : checkTreeNode 11 72 9 [2,0,0,1,4,0,8,6,7,3] [] [] t66617 = true := by
  dsimp only [t66617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105764_ok,t105765_ok,t105766_ok,t105767_ok]
  decide +kernel
def t66616 : CertTree := (.conflictDup 3 6 7 9)
theorem t66616_ok : checkTreeNode 11 72 9 [2,0,0,1,4,8,0,6,7,3] [] [] t66616 = true := by
  decide +kernel
def t66615 : CertTree := (.conflictDup 2 5 7 9)
theorem t66615_ok : checkTreeNode 11 72 9 [2,0,8,1,4,0,0,6,7,3] [] [] t66615 = true := by
  decide +kernel
def t66614 : CertTree := (.conflictDup 0 2 8 10)
theorem t66614_ok : checkTreeNode 11 72 9 [2,8,0,1,4,0,0,6,7,3] [] [] t66614 = true := by
  decide +kernel
def t66613 : CertTree := (.dual 30 [(1,p 0x2aa9062873106962882),(2,p 0x2a88e62863105922082),(2,p 0xf3c631438e1882),(1,p 0xf18c60a1082)] [])
theorem t66613_ok : checkTreeNode 11 72 9 [2,0,0,1,4,0,0,6,7,3] [8] [] t66613 = true := by
  decide +kernel
def t66612 : CertTree := (.branch false t105760 [(1,t105761),(2,t105762),(5,t105763)])
theorem t66612_ok : checkTreeNode 11 72 9 [2,0,0,1,4,0,7,6,8,3] [] [] t66612 = true := by
  dsimp only [t66612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105760_ok,t105761_ok,t105762_ok,t105763_ok]
  decide +kernel
def t66611 : CertTree := (.conflictDup 3 6 6 8)
theorem t66611_ok : checkTreeNode 11 72 9 [2,0,0,1,4,8,7,6,0,3] [] [] t66611 = true := by
  decide +kernel
def t66610 : CertTree := (.conflictDup 2 5 6 8)
theorem t66610_ok : checkTreeNode 11 72 9 [2,0,8,1,4,0,7,6,0,3] [] [] t66610 = true := by
  decide +kernel
def t66609 : CertTree := (.branch false t105756 [(2,t105757),(5,t105758),(8,t105759)])
theorem t66609_ok : checkTreeNode 11 72 9 [2,8,0,1,4,0,7,6,0,3] [] [] t66609 = true := by
  dsimp only [t66609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105756_ok,t105757_ok,t105758_ok,t105759_ok]
  decide +kernel
def t66608 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t66608_ok : checkTreeNode 11 72 9 [2,0,0,1,4,0,7,6,0,3] [8] [] t66608 = true := by
  decide +kernel
def t66607 : CertTree := (.conflictDup 4 6 8 10)
theorem t66607_ok : checkTreeNode 11 72 9 [2,0,0,1,4,7,0,6,8,3] [] [] t66607 = true := by
  decide +kernel
def t66606 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t66606_ok : checkTreeNode 11 72 9 [2,0,0,1,4,7,8,6,0,3] [] [] t66606 = true := by
  decide +kernel
def t66605 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t66605_ok : checkTreeNode 11 72 9 [2,0,8,1,4,7,0,6,0,3] [] [] t66605 = true := by
  decide +kernel
def t66604 : CertTree := (.branch false t105752 [(2,t105753),(6,t105754),(8,t105755)])
theorem t66604_ok : checkTreeNode 11 72 9 [2,8,0,1,4,7,0,6,0,3] [] [] t66604 = true := by
  dsimp only [t66604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105752_ok,t105753_ok,t105754_ok,t105755_ok]
  decide +kernel
def t66603 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t66603_ok : checkTreeNode 11 72 9 [2,0,0,1,4,7,0,6,0,3] [8] [] t66603 = true := by
  decide +kernel
def t66602 : CertTree := (.advance 0 2 t105751)
theorem t66602_ok : checkTreeNode 11 72 9 [2,7,0,1,4,0,0,6,8,3] [] [] t66602 = true := by
  dsimp only [t66602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105751_ok]
  decide +kernel
def t66601 : CertTree := (.advance 0 2 t105750)
theorem t66601_ok : checkTreeNode 11 72 9 [2,7,0,1,4,0,8,6,0,3] [] [] t66601 = true := by
  dsimp only [t66601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105750_ok]
  decide +kernel
def t66600 : CertTree := (.advance 0 2 t105749)
theorem t66600_ok : checkTreeNode 11 72 9 [2,7,0,1,4,8,0,6,0,3] [] [] t66600 = true := by
  dsimp only [t66600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105749_ok]
  decide +kernel
def t66599 : CertTree := (.conflictDup 0 2 2 4)
theorem t66599_ok : checkTreeNode 11 72 9 [2,7,8,1,4,0,0,6,0,3] [] [] t66599 = true := by
  decide +kernel
def t66598 : CertTree := (.dual 10 [(1,p 0xa94941544731431882c418820c2),(1,p 0xa9494113c631431881c318818c2)] [])
theorem t66598_ok : checkTreeNode 11 72 9 [2,7,0,1,4,0,0,6,0,3] [8] [] t66598 = true := by
  decide +kernel
def t66597 : CertTree := (.branch false t105745 [(1,t105746),(2,t105747),(5,t105748)])
theorem t66597_ok : checkTreeNode 11 72 9 [2,0,0,1,4,0,6,8,7,3] [] [] t66597 = true := by
  dsimp only [t66597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105745_ok,t105746_ok,t105747_ok,t105748_ok]
  decide +kernel
def t66596 : CertTree := (.dual 10005 [(667,p 0x2a520e290614828a41079e3882),(1000,p 0xa1082)] [])
theorem t66596_ok : checkTreeNode 11 72 9 [2,0,0,1,4,8,6,0,7,3] [] [] t66596 = true := by
  decide +kernel
def t66595 : CertTree := (.dual 10002 [(313,p 0x2a520e548314398818c3162882),(937,p 0x2a520e3c7314398818c3162882)] [])
theorem t66595_ok : checkTreeNode 11 72 9 [2,0,8,1,4,0,6,0,7,3] [] [] t66595 = true := by
  decide +kernel
def t66594 : CertTree := (.conflictDup 0 2 8 10)
theorem t66594_ok : checkTreeNode 11 72 9 [2,8,0,1,4,0,6,0,7,3] [] [] t66594 = true := by
  decide +kernel
def t66593 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t66593_ok : checkTreeNode 11 72 9 [2,0,0,1,4,0,6,0,7,3] [8] [] t66593 = true := by
  decide +kernel
def t66592 : CertTree := (.branch false t105741 [(1,t105742),(2,t105743),(5,t105744)])
theorem t66592_ok : checkTreeNode 11 72 9 [2,0,0,1,4,0,6,7,8,3] [] [] t66592 = true := by
  dsimp only [t66592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105741_ok,t105742_ok,t105743_ok,t105744_ok]
  decide +kernel
def t66591 : CertTree := (.conflictDup 3 6 6 8)
theorem t66591_ok : checkTreeNode 11 72 9 [2,0,0,1,4,8,6,7,0,3] [] [] t66591 = true := by
  decide +kernel
def t66590 : CertTree := (.conflictDup 2 5 6 8)
theorem t66590_ok : checkTreeNode 11 72 9 [2,0,8,1,4,0,6,7,0,3] [] [] t66590 = true := by
  decide +kernel
def t66589 : CertTree := (.branch false t105737 [(2,t105738),(5,t105739),(8,t105740)])
theorem t66589_ok : checkTreeNode 11 72 9 [2,8,0,1,4,0,6,7,0,3] [] [] t66589 = true := by
  dsimp only [t66589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105737_ok,t105738_ok,t105739_ok,t105740_ok]
  decide +kernel
def t66588 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t66588_ok : checkTreeNode 11 72 9 [2,0,0,1,4,0,6,7,0,3] [8] [] t66588 = true := by
  decide +kernel
def t66587 : CertTree := (.advance 0 2 t105736)
theorem t66587_ok : checkTreeNode 11 72 9 [2,7,0,1,4,0,6,0,8,3] [] [] t66587 = true := by
  dsimp only [t66587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105736_ok]
  decide +kernel
def t66586 : CertTree := (.advance 0 2 t105735)
theorem t66586_ok : checkTreeNode 11 72 9 [2,7,0,1,4,0,6,8,0,3] [] [] t66586 = true := by
  dsimp only [t66586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105735_ok]
  decide +kernel
def t66585 : CertTree := (.dual 10005 [(580,p 0x555290714830a41452083c718830c2),(145,p 0x555290710830841442083c618830c2),(2174,p 0x4a52)] [])
theorem t66585_ok : checkTreeNode 11 72 9 [2,7,0,1,4,8,6,0,0,3] [] [] t66585 = true := by
  decide +kernel
def t66584 : CertTree := (.conflictDup 0 2 2 4)
theorem t66584_ok : checkTreeNode 11 72 9 [2,7,8,1,4,0,6,0,0,3] [] [] t66584 = true := by
  decide +kernel
def t66583 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t66583_ok : checkTreeNode 11 72 9 [2,7,0,1,4,0,6,0,0,3] [8] [] t66583 = true := by
  decide +kernel
def t66582 : CertTree := (.branch false t105730 [(2,t105731),(5,t105732),(6,t105733),(7,t105734)])
theorem t66582_ok : checkTreeNode 11 72 9 [2,6,0,1,4,0,0,0,7,3] [] [] t66582 = true := by
  dsimp only [t66582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105730_ok,t105731_ok,t105732_ok,t105733_ok,t105734_ok]
  decide +kernel
def t66581 : CertTree := (.branch false t105725 [(2,t105726),(5,t105727),(6,t105728),(8,t105729)])
theorem t66581_ok : checkTreeNode 11 72 9 [2,6,0,1,4,0,0,7,0,3] [] [] t66581 = true := by
  dsimp only [t66581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105725_ok,t105726_ok,t105727_ok,t105728_ok,t105729_ok]
  decide +kernel
def t66580 : CertTree := (.branch false t105720 [(2,t105721),(5,t105722),(7,t105723),(8,t105724)])
theorem t66580_ok : checkTreeNode 11 72 9 [2,6,0,1,4,0,7,0,0,3] [] [] t66580 = true := by
  dsimp only [t66580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105720_ok,t105721_ok,t105722_ok,t105723_ok,t105724_ok]
  decide +kernel
def t35301 : CertTree := (.branch false t66613 [(1,t66614),(2,t66615),(5,t66616),(6,t66617)])
theorem t35301_ok : checkTreeNode 11 72 8 [2,0,0,1,4,0,0,6,7,3] [] [] t35301 = true := by
  dsimp only [t35301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66613_ok,t66614_ok,t66615_ok,t66616_ok,t66617_ok]
  decide +kernel
def t35300 : CertTree := (.branch false t66608 [(1,t66609),(2,t66610),(5,t66611),(8,t66612)])
theorem t35300_ok : checkTreeNode 11 72 8 [2,0,0,1,4,0,7,6,0,3] [] [] t35300 = true := by
  dsimp only [t35300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66608_ok,t66609_ok,t66610_ok,t66611_ok,t66612_ok]
  decide +kernel
def t35299 : CertTree := (.branch false t66603 [(1,t66604),(2,t66605),(6,t66606),(8,t66607)])
theorem t35299_ok : checkTreeNode 11 72 8 [2,0,0,1,4,7,0,6,0,3] [] [] t35299 = true := by
  dsimp only [t35299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66603_ok,t66604_ok,t66605_ok,t66606_ok,t66607_ok]
  decide +kernel
def t35298 : CertTree := (.dual 8 [(1,p 0xa949415447314398818c3162882),(2,p 0x4a52)] [])
theorem t35298_ok : checkTreeNode 11 72 8 [2,0,7,1,4,0,0,6,0,3] [] [] t35298 = true := by
  decide +kernel
def t35297 : CertTree := (.branch false t66598 [(2,t66599),(5,t66600),(6,t66601),(8,t66602)])
theorem t35297_ok : checkTreeNode 11 72 8 [2,7,0,1,4,0,0,6,0,3] [] [] t35297 = true := by
  dsimp only [t35297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66598_ok,t66599_ok,t66600_ok,t66601_ok,t66602_ok]
  decide +kernel
def t35296 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873106962882),(2,p 0x1529282a88e62863105922082),(2,p 0xa94940f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t35296_ok : checkTreeNode 11 72 8 [2,0,0,1,4,0,0,6,0,3] [7] [] t35296 = true := by
  decide +kernel
def t35295 : CertTree := (.branch false t66593 [(1,t66594),(2,t66595),(5,t66596),(7,t66597)])
theorem t35295_ok : checkTreeNode 11 72 8 [2,0,0,1,4,0,6,0,7,3] [] [] t35295 = true := by
  dsimp only [t35295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66593_ok,t66594_ok,t66595_ok,t66596_ok,t66597_ok]
  decide +kernel
def t35294 : CertTree := (.branch false t66588 [(1,t66589),(2,t66590),(5,t66591),(8,t66592)])
theorem t35294_ok : checkTreeNode 11 72 8 [2,0,0,1,4,0,6,7,0,3] [] [] t35294 = true := by
  dsimp only [t35294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66588_ok,t66589_ok,t66590_ok,t66591_ok,t66592_ok]
  decide +kernel
def t35293 : CertTree := (.dual 10005 [(667,p 0xaaa520e290614828a41079e3882),(1000,p 0x29290a1082)] [])
theorem t35293_ok : checkTreeNode 11 72 8 [2,0,0,1,4,7,6,0,0,3] [] [] t35293 = true := by
  decide +kernel
def t35292 : CertTree := (.dual 10003 [(1064,p 0xaaa520e44731439881cc3162882),(213,p 0xaaa520e1cc6162082)] [])
theorem t35292_ok : checkTreeNode 11 72 8 [2,0,7,1,4,0,6,0,0,3] [] [] t35292 = true := by
  decide +kernel
def t35291 : CertTree := (.branch false t66583 [(2,t66584),(5,t66585),(7,t66586),(8,t66587)])
theorem t35291_ok : checkTreeNode 11 72 8 [2,7,0,1,4,0,6,0,0,3] [] [] t35291 = true := by
  dsimp only [t35291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66583_ok,t66584_ok,t66585_ok,t66586_ok,t66587_ok]
  decide +kernel
def t35290 : CertTree := (.dual 8 [(1,p 0x1554a41c88e62863105922082),(1,p 0x2a421034631438a1082)] [])
theorem t35290_ok : checkTreeNode 11 72 8 [2,0,0,1,4,0,6,0,0,3] [7] [] t35290 = true := by
  decide +kernel
def t35289 : CertTree := (.advance 0 2 t66582)
theorem t35289_ok : checkTreeNode 11 72 8 [2,6,0,1,4,0,0,0,7,3] [] [] t35289 = true := by
  dsimp only [t35289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66582_ok]
  decide +kernel
def t35288 : CertTree := (.advance 0 2 t66581)
theorem t35288_ok : checkTreeNode 11 72 8 [2,6,0,1,4,0,0,7,0,3] [] [] t35288 = true := by
  dsimp only [t35288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66581_ok]
  decide +kernel
def t35287 : CertTree := (.advance 0 2 t66580)
theorem t35287_ok : checkTreeNode 11 72 8 [2,6,0,1,4,0,7,0,0,3] [] [] t35287 = true := by
  dsimp only [t35287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66580_ok]
  decide +kernel
def t35286 : CertTree := (.dual 9998 [(833,p 0xaaaa90730839441c834618830c2),(1667,p 0xaa239ce),(833,p 0x2a4210)] [])
theorem t35286_ok : checkTreeNode 11 72 8 [2,6,0,1,4,7,0,0,0,3] [] [] t35286 = true := by
  decide +kernel
def t35285 : CertTree := (.conflictDup 0 2 2 4)
theorem t35285_ok : checkTreeNode 11 72 8 [2,6,7,1,4,0,0,0,0,3] [] [] t35285 = true := by
  decide +kernel
def t35284 : CertTree := (.dual 10002 [(370,p 0x155554c8314418834618830c2),(618,p 0x1555544731439882c518828c2),(61,p 0x154cf3463143188),(247,p 0x2a99e318c),(432,p 0x2a89e318c),(247,p 0xaa239ce),(62,p 0x2a4210),(617,p 0x264210),(679,p 0x4a52)] [])
theorem t35284_ok : checkTreeNode 11 72 8 [2,6,0,1,4,0,0,0,0,3] [7] [] t35284 = true := by
  decide +kernel
def t15850 : CertTree := (.branch false t35296 [(1,t35297),(2,t35298),(5,t35299),(6,t35300),(8,t35301)])
theorem t15850_ok : checkTreeNode 11 72 7 [2,0,0,1,4,0,0,6,0,3] [] [] t15850 = true := by
  dsimp only [t15850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35296_ok,t35297_ok,t35298_ok,t35299_ok,t35300_ok,t35301_ok]
  decide +kernel
def t15849 : CertTree := (.branch false t35290 [(1,t35291),(2,t35292),(5,t35293),(7,t35294),(8,t35295)])
theorem t15849_ok : checkTreeNode 11 72 7 [2,0,0,1,4,0,6,0,0,3] [] [] t15849 = true := by
  dsimp only [t15849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35290_ok,t35291_ok,t35292_ok,t35293_ok,t35294_ok,t35295_ok]
  decide +kernel
def t15848 : CertTree := (.dual 10000 [(312,p 0x1555528e612728939079a3082),(313,p 0x1555524e610728839069a3082),(938,p 0x154c739c48a1082),(156,p 0x1544739c48a1082),(781,p 0x5511ce70a1082)] [])
theorem t15848_ok : checkTreeNode 11 72 7 [2,0,0,1,4,6,0,0,0,3] [] [] t15848 = true := by
  decide +kernel
def t15847 : CertTree := (.dual 8 [(1,p 0x155553c731439881cc3162882)] [])
theorem t15847_ok : checkTreeNode 11 72 7 [2,0,6,1,4,0,0,0,0,3] [] [] t15847 = true := by
  decide +kernel
def t15846 : CertTree := (.branch false t35284 [(2,t35285),(5,t35286),(6,t35287),(7,t35288),(8,t35289)])
theorem t15846_ok : checkTreeNode 11 72 7 [2,6,0,1,4,0,0,0,0,3] [] [] t15846 = true := by
  dsimp only [t15846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35284_ok,t35285_ok,t35286_ok,t35287_ok,t35288_ok,t35289_ok]
  decide +kernel
end Pure11L72
