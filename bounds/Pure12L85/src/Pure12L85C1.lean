import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t150322 : CertTree := (.conflictDup 5 7 8 10)
theorem t150322_ok : checkTreeNode 12 85 12 [4,1,0,0,8,7,10,2,11,6,3] [] [] t150322 = true := by
  decide +kernel
def t150321 : CertTree := (.conflictDup 3 5 5 8)
theorem t150321_ok : checkTreeNode 12 85 12 [4,1,0,11,8,7,10,2,0,6,3] [] [] t150321 = true := by
  decide +kernel
def t150320 : CertTree := (.conflictDup 1 3 6 8)
theorem t150320_ok : checkTreeNode 12 85 12 [4,1,11,0,8,7,10,2,0,6,3] [] [] t150320 = true := by
  decide +kernel
def t150319 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150319_ok : checkTreeNode 12 85 12 [4,1,0,0,8,7,10,2,0,6,3] [11] [] t150319 = true := by
  decide +kernel
def t150318 : CertTree := (.dual 4 [(1,p 0x2241cc24318818c2)] [])
theorem t150318_ok : checkTreeNode 12 85 12 [4,1,0,10,8,7,0,2,11,6,3] [] [] t150318 = true := by
  decide +kernel
def t150317 : CertTree := (.conflictDup 3 5 5 7)
theorem t150317_ok : checkTreeNode 12 85 12 [4,1,0,10,8,7,11,2,0,6,3] [] [] t150317 = true := by
  decide +kernel
def t150316 : CertTree := (.dual 10003 [(455,p 0x2e5a5054839841ca),(909,p 0x2e5a504c839841ca)] [])
theorem t150316_ok : checkTreeNode 12 85 12 [4,1,11,10,8,7,0,2,0,6,3] [] [] t150316 = true := by
  decide +kernel
def t150315 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150315_ok : checkTreeNode 12 85 12 [4,1,0,10,8,7,0,2,0,6,3] [11] [] t150315 = true := by
  decide +kernel
def t150314 : CertTree := (.conflictDup 5 7 8 10)
theorem t150314_ok : checkTreeNode 12 85 12 [4,1,0,8,0,7,10,2,11,6,3] [] [] t150314 = true := by
  decide +kernel
def t150313 : CertTree := (.conflictDup 3 5 5 8)
theorem t150313_ok : checkTreeNode 12 85 12 [4,1,0,8,11,7,10,2,0,6,3] [] [] t150313 = true := by
  decide +kernel
def t150312 : CertTree := (.conflictDup 1 3 6 8)
theorem t150312_ok : checkTreeNode 12 85 12 [4,1,11,8,0,7,10,2,0,6,3] [] [] t150312 = true := by
  decide +kernel
def t150311 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150311_ok : checkTreeNode 12 85 12 [4,1,0,8,0,7,10,2,0,6,3] [11] [] t150311 = true := by
  decide +kernel
def t150310 : CertTree := (.conflictDup 4 6 8 10)
theorem t150310_ok : checkTreeNode 12 85 12 [4,1,0,8,10,7,0,2,11,6,3] [] [] t150310 = true := by
  decide +kernel
def t150309 : CertTree := (.conflictDup 3 5 5 7)
theorem t150309_ok : checkTreeNode 12 85 12 [4,1,0,8,10,7,11,2,0,6,3] [] [] t150309 = true := by
  decide +kernel
def t150308 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t150308_ok : checkTreeNode 12 85 12 [4,1,11,8,10,7,0,2,0,6,3] [] [] t150308 = true := by
  decide +kernel
def t150307 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150307_ok : checkTreeNode 12 85 12 [4,1,0,8,10,7,0,2,0,6,3] [11] [] t150307 = true := by
  decide +kernel
def t150306 : CertTree := (.conflictDup 5 8 8 11)
theorem t150306_ok : checkTreeNode 12 85 12 [4,1,0,0,7,8,10,2,11,6,3] [] [] t150306 = true := by
  decide +kernel
def t150305 : CertTree := (.conflictDup 3 5 5 7)
theorem t150305_ok : checkTreeNode 12 85 12 [4,1,0,11,7,8,10,2,0,6,3] [] [] t150305 = true := by
  decide +kernel
def t150304 : CertTree := (.conflictDup 1 3 6 8)
theorem t150304_ok : checkTreeNode 12 85 12 [4,1,11,0,7,8,10,2,0,6,3] [] [] t150304 = true := by
  decide +kernel
def t150303 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150303_ok : checkTreeNode 12 85 12 [4,1,0,0,7,8,10,2,0,6,3] [11] [] t150303 = true := by
  decide +kernel
def t150302 : CertTree := (.conflictDup 3 5 8 10)
theorem t150302_ok : checkTreeNode 12 85 12 [4,1,0,10,7,8,0,2,11,6,3] [] [] t150302 = true := by
  decide +kernel
def t150301 : CertTree := (.dual 9997 [(417,p 0x172d2816938b4984a4a34618830c2),(416,p 0xb96940b49c524c34618830c2)] [])
theorem t150301_ok : checkTreeNode 12 85 12 [4,1,0,10,7,8,11,2,0,6,3] [] [] t150301 = true := by
  decide +kernel
def t150300 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t150300_ok : checkTreeNode 12 85 12 [4,1,11,10,7,8,0,2,0,6,3] [] [] t150300 = true := by
  decide +kernel
def t150299 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150299_ok : checkTreeNode 12 85 12 [4,1,0,10,7,8,0,2,0,6,3] [11] [] t150299 = true := by
  decide +kernel
def t150298 : CertTree := (.conflictDup 5 8 8 11)
theorem t150298_ok : checkTreeNode 12 85 12 [4,1,0,7,0,8,10,2,11,6,3] [] [] t150298 = true := by
  decide +kernel
def t150297 : CertTree := (.conflictDup 3 5 5 7)
theorem t150297_ok : checkTreeNode 12 85 12 [4,1,0,7,11,8,10,2,0,6,3] [] [] t150297 = true := by
  decide +kernel
def t150296 : CertTree := (.conflictDup 1 3 6 8)
theorem t150296_ok : checkTreeNode 12 85 12 [4,1,11,7,0,8,10,2,0,6,3] [] [] t150296 = true := by
  decide +kernel
def t150295 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150295_ok : checkTreeNode 12 85 12 [4,1,0,7,0,8,10,2,0,6,3] [11] [] t150295 = true := by
  decide +kernel
def t150294 : CertTree := (.conflictDup 3 5 8 10)
theorem t150294_ok : checkTreeNode 12 85 12 [4,1,0,7,10,8,0,2,11,6,3] [] [] t150294 = true := by
  decide +kernel
def t150293 : CertTree := (.dual 10003 [(526,p 0xb96940b49c4a4c34518828c2),(527,p 0x5cb4a05a4e2c518828c2)] [])
theorem t150293_ok : checkTreeNode 12 85 12 [4,1,0,7,10,8,11,2,0,6,3] [] [] t150293 = true := by
  decide +kernel
def t150292 : CertTree := (.conflictDup 2 4 4 6)
theorem t150292_ok : checkTreeNode 12 85 12 [4,1,11,7,10,8,0,2,0,6,3] [] [] t150292 = true := by
  decide +kernel
def t150291 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150291_ok : checkTreeNode 12 85 12 [4,1,0,7,10,8,0,2,0,6,3] [11] [] t150291 = true := by
  decide +kernel
def t150290 : CertTree := (.conflictDup 3 6 7 11)
theorem t150290_ok : checkTreeNode 12 85 12 [4,1,0,9,8,6,0,2,11,7,3] [] [] t150290 = true := by
  decide +kernel
def t150289 : CertTree := (.conflictDup 3 5 5 7)
theorem t150289_ok : checkTreeNode 12 85 12 [4,1,0,9,8,6,11,2,0,7,3] [] [] t150289 = true := by
  decide +kernel
def t150288 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t150288_ok : checkTreeNode 12 85 12 [4,1,11,9,8,6,0,2,0,7,3] [] [] t150288 = true := by
  decide +kernel
def t150287 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150287_ok : checkTreeNode 12 85 12 [4,1,0,9,8,6,0,2,0,7,3] [11] [] t150287 = true := by
  decide +kernel
def t150286 : CertTree := (.conflictDup 3 6 7 11)
theorem t150286_ok : checkTreeNode 12 85 12 [4,1,0,8,9,6,0,2,11,7,3] [] [] t150286 = true := by
  decide +kernel
def t150285 : CertTree := (.conflictDup 3 5 5 7)
theorem t150285_ok : checkTreeNode 12 85 12 [4,1,0,8,9,6,11,2,0,7,3] [] [] t150285 = true := by
  decide +kernel
def t150284 : CertTree := (.dual 10000 [(741,p 0x5cb4a0890730839439c8),(740,p 0x2e5a5044839839ca),(371,p 0x5a523c739839ca)] [])
theorem t150284_ok : checkTreeNode 12 85 12 [4,1,11,8,9,6,0,2,0,7,3] [] [] t150284 = true := by
  decide +kernel
def t150283 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150283_ok : checkTreeNode 12 85 12 [4,1,0,8,9,6,0,2,0,7,3] [11] [] t150283 = true := by
  decide +kernel
def t110864 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24418818c2)] [])
theorem t110864_ok : checkTreeNode 12 85 11 [4,1,0,0,8,7,0,2,10,6,3] [] [] t110864 = true := by
  decide +kernel
def t110863 : CertTree := (.branch false t150319 [(2,t150320),(3,t150321),(8,t150322)])
theorem t110863_ok : checkTreeNode 12 85 11 [4,1,0,0,8,7,10,2,0,6,3] [] [] t110863 = true := by
  dsimp only [t110863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150319_ok,t150320_ok,t150321_ok,t150322_ok]
  decide +kernel
def t110862 : CertTree := (.branch false t150315 [(2,t150316),(6,t150317),(8,t150318)])
theorem t110862_ok : checkTreeNode 12 85 11 [4,1,0,10,8,7,0,2,0,6,3] [] [] t110862 = true := by
  dsimp only [t110862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150315_ok,t150316_ok,t150317_ok,t150318_ok]
  decide +kernel
def t110861 : CertTree := (.conflictDup 0 3 4 6)
theorem t110861_ok : checkTreeNode 12 85 11 [4,1,10,0,8,7,0,2,0,6,3] [] [] t110861 = true := by
  decide +kernel
def t110860 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t110860_ok : checkTreeNode 12 85 11 [4,1,0,0,8,7,0,2,0,6,3] [10] [] t110860 = true := by
  decide +kernel
def t110859 : CertTree := (.dual 8 [(1,p 0x1320e61a314824318818c2),(1,p 0x111ce61a314824318818c2)] [])
theorem t110859_ok : checkTreeNode 12 85 11 [4,1,0,8,0,7,0,2,10,6,3] [] [] t110859 = true := by
  decide +kernel
def t110858 : CertTree := (.branch false t150311 [(2,t150312),(4,t150313),(8,t150314)])
theorem t110858_ok : checkTreeNode 12 85 11 [4,1,0,8,0,7,10,2,0,6,3] [] [] t110858 = true := by
  dsimp only [t110858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150311_ok,t150312_ok,t150313_ok,t150314_ok]
  decide +kernel
def t110857 : CertTree := (.branch false t150307 [(2,t150308),(6,t150309),(8,t150310)])
theorem t110857_ok : checkTreeNode 12 85 11 [4,1,0,8,10,7,0,2,0,6,3] [] [] t110857 = true := by
  dsimp only [t110857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150307_ok,t150308_ok,t150309_ok,t150310_ok]
  decide +kernel
def t110856 : CertTree := (.dual 5 [(1,p 0xb94941120e61a3148),(1,p 0x739c294a)] [])
theorem t110856_ok : checkTreeNode 12 85 11 [4,1,10,8,0,7,0,2,0,6,3] [] [] t110856 = true := by
  decide +kernel
def t110855 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t110855_ok : checkTreeNode 12 85 11 [4,1,0,8,0,7,0,2,0,6,3] [10] [] t110855 = true := by
  decide +kernel
def t110854 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t110854_ok : checkTreeNode 12 85 11 [4,1,0,0,7,8,0,2,10,6,3] [] [] t110854 = true := by
  decide +kernel
def t110853 : CertTree := (.branch false t150303 [(2,t150304),(3,t150305),(8,t150306)])
theorem t110853_ok : checkTreeNode 12 85 11 [4,1,0,0,7,8,10,2,0,6,3] [] [] t110853 = true := by
  dsimp only [t110853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150303_ok,t150304_ok,t150305_ok,t150306_ok]
  decide +kernel
def t110852 : CertTree := (.branch false t150299 [(2,t150300),(6,t150301),(8,t150302)])
theorem t110852_ok : checkTreeNode 12 85 11 [4,1,0,10,7,8,0,2,0,6,3] [] [] t110852 = true := by
  dsimp only [t110852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150299_ok,t150300_ok,t150301_ok,t150302_ok]
  decide +kernel
def t110851 : CertTree := (.conflictDup 0 3 4 6)
theorem t110851_ok : checkTreeNode 12 85 11 [4,1,10,0,7,8,0,2,0,6,3] [] [] t110851 = true := by
  decide +kernel
def t110850 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t110850_ok : checkTreeNode 12 85 11 [4,1,0,0,7,8,0,2,0,6,3] [10] [] t110850 = true := by
  decide +kernel
def t110849 : CertTree := (.dual 8 [(1,p 0x1320e61a314824318818c2),(1,p 0x111ce61a314824318818c2)] [])
theorem t110849_ok : checkTreeNode 12 85 11 [4,1,0,7,0,8,0,2,10,6,3] [] [] t110849 = true := by
  decide +kernel
def t110848 : CertTree := (.branch false t150295 [(2,t150296),(4,t150297),(8,t150298)])
theorem t110848_ok : checkTreeNode 12 85 11 [4,1,0,7,0,8,10,2,0,6,3] [] [] t110848 = true := by
  dsimp only [t110848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150295_ok,t150296_ok,t150297_ok,t150298_ok]
  decide +kernel
def t110847 : CertTree := (.branch false t150291 [(2,t150292),(6,t150293),(8,t150294)])
theorem t110847_ok : checkTreeNode 12 85 11 [4,1,0,7,10,8,0,2,0,6,3] [] [] t110847 = true := by
  dsimp only [t110847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150291_ok,t150292_ok,t150293_ok,t150294_ok]
  decide +kernel
def t110846 : CertTree := (.dual 10003 [(1429,p 0x172d282641cc3c62902946),(1428,p 0x739c294a)] [])
theorem t110846_ok : checkTreeNode 12 85 11 [4,1,10,7,0,8,0,2,0,6,3] [] [] t110846 = true := by
  decide +kernel
def t110845 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t110845_ok : checkTreeNode 12 85 11 [4,1,0,7,0,8,0,2,0,6,3] [10] [] t110845 = true := by
  decide +kernel
def t110844 : CertTree := (.branch false t150287 [(2,t150288),(6,t150289),(8,t150290)])
theorem t110844_ok : checkTreeNode 12 85 11 [4,1,0,9,8,6,0,2,0,7,3] [] [] t110844 = true := by
  dsimp only [t110844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150287_ok,t150288_ok,t150289_ok,t150290_ok]
  decide +kernel
def t110843 : CertTree := (.branch false t150283 [(2,t150284),(6,t150285),(8,t150286)])
theorem t110843_ok : checkTreeNode 12 85 11 [4,1,0,8,9,6,0,2,0,7,3] [] [] t110843 = true := by
  dsimp only [t110843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150283_ok,t150284_ok,t150285_ok,t150286_ok]
  decide +kernel
def t72803 : CertTree := (.branch false t110860 [(2,t110861),(3,t110862),(6,t110863),(8,t110864)])
theorem t72803_ok : checkTreeNode 12 85 10 [4,1,0,0,8,7,0,2,0,6,3] [] [] t72803 = true := by
  dsimp only [t72803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110860_ok,t110861_ok,t110862_ok,t110863_ok,t110864_ok]
  decide +kernel
def t72802 : CertTree := (.branch false t110855 [(2,t110856),(4,t110857),(6,t110858),(8,t110859)])
theorem t72802_ok : checkTreeNode 12 85 10 [4,1,0,8,0,7,0,2,0,6,3] [] [] t72802 = true := by
  dsimp only [t72802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110855_ok,t110856_ok,t110857_ok,t110858_ok,t110859_ok]
  decide +kernel
def t72801 : CertTree := (.branch false t110850 [(2,t110851),(3,t110852),(6,t110853),(8,t110854)])
theorem t72801_ok : checkTreeNode 12 85 10 [4,1,0,0,7,8,0,2,0,6,3] [] [] t72801 = true := by
  dsimp only [t72801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110850_ok,t110851_ok,t110852_ok,t110853_ok,t110854_ok]
  decide +kernel
def t72800 : CertTree := (.branch false t110845 [(2,t110846),(4,t110847),(6,t110848),(8,t110849)])
theorem t72800_ok : checkTreeNode 12 85 10 [4,1,0,7,0,8,0,2,0,6,3] [] [] t72800 = true := by
  dsimp only [t72800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110845_ok,t110846_ok,t110847_ok,t110848_ok,t110849_ok]
  decide +kernel
def t72799 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24418818c2)] [])
theorem t72799_ok : checkTreeNode 12 85 10 [4,1,0,0,8,6,0,2,9,7,3] [] [] t72799 = true := by
  decide +kernel
def t72798 : CertTree := (.dual 9999 [(714,p 0x5cb4a05a4e292612929134618828c2),(715,p 0x99294091c318818c2)] [])
theorem t72798_ok : checkTreeNode 12 85 10 [4,1,0,0,8,6,9,2,0,7,3] [] [] t72798 = true := by
  decide +kernel
def t72797 : CertTree := (.advance 9 11 t110844)
theorem t72797_ok : checkTreeNode 12 85 10 [4,1,0,9,8,6,0,2,0,7,3] [] [] t72797 = true := by
  dsimp only [t72797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110844_ok]
  decide +kernel
def t72796 : CertTree := (.conflictDup 1 3 9 11)
theorem t72796_ok : checkTreeNode 12 85 10 [4,1,9,0,8,6,0,2,0,7,3] [] [] t72796 = true := by
  decide +kernel
def t72795 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t72795_ok : checkTreeNode 12 85 10 [4,1,0,0,8,6,0,2,0,7,3] [9] [] t72795 = true := by
  decide +kernel
def t72794 : CertTree := (.dual 10002 [(333,p 0x1524e622394824418820c2),(1334,p 0x1120e61e314824418820c2)] [])
theorem t72794_ok : checkTreeNode 12 85 10 [4,1,0,8,0,6,0,2,9,7,3] [] [] t72794 = true := by
  decide +kernel
def t72793 : CertTree := (.dual 10004 [(313,p 0x5cb4a05a4e292622414834618830c2),(937,p 0x2e5a50252722314824418820c2),(312,p 0xe18c4)] [])
theorem t72793_ok : checkTreeNode 12 85 10 [4,1,0,8,0,6,9,2,0,7,3] [] [] t72793 = true := by
  decide +kernel
def t72792 : CertTree := (.advance 9 11 t110843)
theorem t72792_ok : checkTreeNode 12 85 10 [4,1,0,8,9,6,0,2,0,7,3] [] [] t72792 = true := by
  dsimp only [t72792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t110843_ok]
  decide +kernel
def t72791 : CertTree := (.conflictDup 1 3 9 11)
theorem t72791_ok : checkTreeNode 12 85 10 [4,1,9,8,0,6,0,2,0,7,3] [] [] t72791 = true := by
  decide +kernel
def t72790 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t72790_ok : checkTreeNode 12 85 10 [4,1,0,8,0,6,0,2,0,7,3] [9] [] t72790 = true := by
  decide +kernel
def t72789 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t72789_ok : checkTreeNode 12 85 10 [4,1,0,0,6,8,0,2,9,7,3] [] [] t72789 = true := by
  decide +kernel
def t72788 : CertTree := (.dual 9999 [(714,p 0x5cb4a05a4e292612929134618828c2),(715,p 0x99294091c318818c2)] [])
theorem t72788_ok : checkTreeNode 12 85 10 [4,1,0,0,6,8,9,2,0,7,3] [] [] t72788 = true := by
  decide +kernel
def t72787 : CertTree := (.dual 10003 [(286,p 0x5cb4a0b94730939441c834618828c2),(857,p 0x2e5a504c839841ca2c518820c2),(571,p 0x4a52)] [])
theorem t72787_ok : checkTreeNode 12 85 10 [4,1,0,9,6,8,0,2,0,7,3] [] [] t72787 = true := by
  decide +kernel
def t72786 : CertTree := (.conflictDup 1 3 9 11)
theorem t72786_ok : checkTreeNode 12 85 10 [4,1,9,0,6,8,0,2,0,7,3] [] [] t72786 = true := by
  decide +kernel
def t72785 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t72785_ok : checkTreeNode 12 85 10 [4,1,0,0,6,8,0,2,0,7,3] [9] [] t72785 = true := by
  decide +kernel
def t39360 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t39360_ok : checkTreeNode 12 85 9 [4,1,0,0,0,7,0,2,8,6,3] [] [] t39360 = true := by
  decide +kernel
def t39359 : CertTree := (.dual 10003 [(1429,p 0x5cb4a04a4e44d24418820c2),(714,p 0x1648e18c4),(714,p 0x162108)] [])
theorem t39359_ok : checkTreeNode 12 85 9 [4,1,0,0,0,7,8,2,0,6,3] [] [] t39359 = true := by
  decide +kernel
def t39358 : CertTree := (.advance 9 11 t72803)
theorem t39358_ok : checkTreeNode 12 85 9 [4,1,0,0,8,7,0,2,0,6,3] [] [] t39358 = true := by
  dsimp only [t39358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72803_ok]
  decide +kernel
def t39357 : CertTree := (.advance 9 11 t72802)
theorem t39357_ok : checkTreeNode 12 85 9 [4,1,0,8,0,7,0,2,0,6,3] [] [] t39357 = true := by
  dsimp only [t39357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72802_ok]
  decide +kernel
def t39356 : CertTree := (.conflictDup 1 3 9 11)
theorem t39356_ok : checkTreeNode 12 85 9 [4,1,8,0,0,7,0,2,0,6,3] [] [] t39356 = true := by
  decide +kernel
def t39355 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t39355_ok : checkTreeNode 12 85 9 [4,1,0,0,0,7,0,2,0,6,3] [8] [] t39355 = true := by
  decide +kernel
def t39354 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t39354_ok : checkTreeNode 12 85 9 [4,1,0,0,7,0,0,2,8,6,3] [] [] t39354 = true := by
  decide +kernel
def t39353 : CertTree := (.dual 8 [(1,p 0xb96940a49c890628d2c518820c2),(1,p 0x318c)] [])
theorem t39353_ok : checkTreeNode 12 85 9 [4,1,0,0,7,0,8,2,0,6,3] [] [] t39353 = true := by
  decide +kernel
def t39352 : CertTree := (.advance 9 11 t72801)
theorem t39352_ok : checkTreeNode 12 85 9 [4,1,0,0,7,8,0,2,0,6,3] [] [] t39352 = true := by
  dsimp only [t39352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72801_ok]
  decide +kernel
def t39351 : CertTree := (.dual 8 [(1,p 0xb96941544831431882c518820c2),(1,p 0x318c)] [])
theorem t39351_ok : checkTreeNode 12 85 9 [4,1,0,8,7,0,0,2,0,6,3] [] [] t39351 = true := by
  decide +kernel
def t39350 : CertTree := (.conflictDup 1 3 9 11)
theorem t39350_ok : checkTreeNode 12 85 9 [4,1,8,0,7,0,0,2,0,6,3] [] [] t39350 = true := by
  decide +kernel
def t39349 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t39349_ok : checkTreeNode 12 85 9 [4,1,0,0,7,0,0,2,0,6,3] [8] [] t39349 = true := by
  decide +kernel
def t39348 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t39348_ok : checkTreeNode 12 85 9 [4,1,0,7,0,0,0,2,8,6,3] [] [] t39348 = true := by
  decide +kernel
def t39347 : CertTree := (.dual 10002 [(385,p 0xb96940b49c9a231482c518828c2),(384,p 0xb96940a49c8a231482c518828c2),(385,p 0xb96940a49c8a231482c518820c2),(1538,p 0x318c)] [])
theorem t39347_ok : checkTreeNode 12 85 9 [4,1,0,7,0,0,8,2,0,6,3] [] [] t39347 = true := by
  decide +kernel
def t39346 : CertTree := (.advance 9 11 t72800)
theorem t39346_ok : checkTreeNode 12 85 9 [4,1,0,7,0,8,0,2,0,6,3] [] [] t39346 = true := by
  dsimp only [t39346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72800_ok]
  decide +kernel
def t39345 : CertTree := (.dual 8 [(1,p 0xb96941544831431882c518820c2),(1,p 0x318c)] [])
theorem t39345_ok : checkTreeNode 12 85 9 [4,1,0,7,8,0,0,2,0,6,3] [] [] t39345 = true := by
  decide +kernel
def t39344 : CertTree := (.conflictDup 1 3 9 11)
theorem t39344_ok : checkTreeNode 12 85 9 [4,1,8,7,0,0,0,2,0,6,3] [] [] t39344 = true := by
  decide +kernel
def t39343 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t39343_ok : checkTreeNode 12 85 9 [4,1,0,7,0,0,0,2,0,6,3] [8] [] t39343 = true := by
  decide +kernel
def t39342 : CertTree := (.conflictDup 7 9 9 11)
theorem t39342_ok : checkTreeNode 12 85 9 [4,1,0,0,0,6,0,2,8,7,3] [] [] t39342 = true := by
  decide +kernel
def t39341 : CertTree := (.conflictDup 6 8 9 11)
theorem t39341_ok : checkTreeNode 12 85 9 [4,1,0,0,0,6,8,2,0,7,3] [] [] t39341 = true := by
  decide +kernel
def t39340 : CertTree := (.branch false t72795 [(2,t72796),(3,t72797),(6,t72798),(8,t72799)])
theorem t39340_ok : checkTreeNode 12 85 9 [4,1,0,0,8,6,0,2,0,7,3] [] [] t39340 = true := by
  dsimp only [t39340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72795_ok,t72796_ok,t72797_ok,t72798_ok,t72799_ok]
  decide +kernel
def t39339 : CertTree := (.branch false t72790 [(2,t72791),(4,t72792),(6,t72793),(8,t72794)])
theorem t39339_ok : checkTreeNode 12 85 9 [4,1,0,8,0,6,0,2,0,7,3] [] [] t39339 = true := by
  dsimp only [t39339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72790_ok,t72791_ok,t72792_ok,t72793_ok,t72794_ok]
  decide +kernel
def t39338 : CertTree := (.dual 33 [(3,p 0xb96941320e62268a41852082102),(1,p 0xb96941120e61a58841842082102),(2,p 0x264a5020e71a2108),(2,p 0x4a5220e7162108)] [])
theorem t39338_ok : checkTreeNode 12 85 9 [4,1,8,0,0,6,0,2,0,7,3] [] [] t39338 = true := by
  decide +kernel
def t39337 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t39337_ok : checkTreeNode 12 85 9 [4,1,0,0,0,6,0,2,0,7,3] [8] [] t39337 = true := by
  decide +kernel
def t39336 : CertTree := (.conflictDup 7 9 9 11)
theorem t39336_ok : checkTreeNode 12 85 9 [4,1,0,0,6,0,0,2,8,7,3] [] [] t39336 = true := by
  decide +kernel
def t39335 : CertTree := (.conflictDup 6 8 9 11)
theorem t39335_ok : checkTreeNode 12 85 9 [4,1,0,0,6,0,8,2,0,7,3] [] [] t39335 = true := by
  decide +kernel
def t39334 : CertTree := (.branch false t72785 [(2,t72786),(3,t72787),(6,t72788),(8,t72789)])
theorem t39334_ok : checkTreeNode 12 85 9 [4,1,0,0,6,8,0,2,0,7,3] [] [] t39334 = true := by
  dsimp only [t39334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72785_ok,t72786_ok,t72787_ok,t72788_ok,t72789_ok]
  decide +kernel
def t39333 : CertTree := (.dual 10003 [(455,p 0xb96941544831431882c518820c2),(454,p 0xb96941344831431882c518820c2),(455,p 0xb969413448314318824418820c2),(454,p 0x318c)] [])
theorem t39333_ok : checkTreeNode 12 85 9 [4,1,0,8,6,0,0,2,0,7,3] [] [] t39333 = true := by
  decide +kernel
def t39332 : CertTree := (.dual 9 [(1,p 0xb96941544831468a41852082902),(1,p 0x25291e318c)] [])
theorem t39332_ok : checkTreeNode 12 85 9 [4,1,8,0,6,0,0,2,0,7,3] [] [] t39332 = true := by
  decide +kernel
def t39331 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t39331_ok : checkTreeNode 12 85 9 [4,1,0,0,6,0,0,2,0,7,3] [8] [] t39331 = true := by
  decide +kernel
def t19537 : CertTree := (.conflictDup 7 9 9 11)
theorem t19537_ok : checkTreeNode 12 85 8 [4,1,0,0,0,0,0,2,7,6,3] [] [] t19537 = true := by
  decide +kernel
def t19536 : CertTree := (.conflictDup 6 8 9 11)
theorem t19536_ok : checkTreeNode 12 85 8 [4,1,0,0,0,0,7,2,0,6,3] [] [] t19536 = true := by
  decide +kernel
def t19535 : CertTree := (.branch false t39355 [(2,t39356),(3,t39357),(4,t39358),(6,t39359),(8,t39360)])
theorem t19535_ok : checkTreeNode 12 85 8 [4,1,0,0,0,7,0,2,0,6,3] [] [] t19535 = true := by
  dsimp only [t19535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39355_ok,t39356_ok,t39357_ok,t39358_ok,t39359_ok,t39360_ok]
  decide +kernel
def t19534 : CertTree := (.branch false t39349 [(2,t39350),(3,t39351),(5,t39352),(6,t39353),(8,t39354)])
theorem t19534_ok : checkTreeNode 12 85 8 [4,1,0,0,7,0,0,2,0,6,3] [] [] t19534 = true := by
  dsimp only [t19534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39349_ok,t39350_ok,t39351_ok,t39352_ok,t39353_ok,t39354_ok]
  decide +kernel
def t19533 : CertTree := (.branch false t39343 [(2,t39344),(4,t39345),(5,t39346),(6,t39347),(8,t39348)])
theorem t19533_ok : checkTreeNode 12 85 8 [4,1,0,7,0,0,0,2,0,6,3] [] [] t19533 = true := by
  dsimp only [t19533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39343_ok,t39344_ok,t39345_ok,t39346_ok,t39347_ok,t39348_ok]
  decide +kernel
def t19532 : CertTree := (.dual 1 [(1,p 0x25291e6962108)] [])
theorem t19532_ok : checkTreeNode 12 85 8 [4,1,7,0,0,0,0,2,0,6,3] [] [] t19532 = true := by
  decide +kernel
def t19531 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f34518828c2),(1,p 0x2e5a504d13cd2c418820c2),(2,p 0x2e5a504513cd24418820c2),(3,p 0x5a5244f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t19531_ok : checkTreeNode 12 85 8 [4,1,0,0,0,0,0,2,0,6,3] [7] [] t19531 = true := by
  decide +kernel
def t19530 : CertTree := (.branch false t39337 [(2,t39338),(3,t39339),(4,t39340),(6,t39341),(8,t39342)])
theorem t19530_ok : checkTreeNode 12 85 8 [4,1,0,0,0,6,0,2,0,7,3] [] [] t19530 = true := by
  dsimp only [t19530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39337_ok,t39338_ok,t39339_ok,t39340_ok,t39341_ok,t39342_ok]
  decide +kernel
def t19529 : CertTree := (.dual 10003 [(556,p 0x2e5a922d482649cc44d24418820c2),(1111,p 0x2e5a922d482241cc3cd24418820c2)] [])
theorem t19529_ok : checkTreeNode 12 85 8 [4,1,0,0,0,6,0,2,7,0,3] [] [] t19529 = true := by
  decide +kernel
def t19528 : CertTree := (.dual 9996 [(370,p 0x2eb96940b49c5a4c4d134618830c2),(741,p 0x175ca4a04a4e3cd24418820c2),(370,p 0xba64a503491c318818c2)] [])
theorem t19528_ok : checkTreeNode 12 85 8 [4,1,0,0,0,6,7,2,0,0,3] [] [] t19528 = true := by
  decide +kernel
def t19527 : CertTree := (.dual 10003 [(952,p 0x2eb96941320e610728d2c518820c2),(477,p 0x2eb96941320e610728d24418818c2)] [])
theorem t19527_ok : checkTreeNode 12 85 8 [4,1,0,0,7,6,0,2,0,0,3] [] [] t19527 = true := by
  decide +kernel
def t19526 : CertTree := (.dual 10003 [(208,p 0x2eb96941728e622414834618830c2),(209,p 0x2eb96941524e622414834618830c2),(833,p 0x2eb96941320e61e314824418820c2)] [])
theorem t19526_ok : checkTreeNode 12 85 8 [4,1,0,7,0,6,0,2,0,0,3] [] [] t19526 = true := by
  decide +kernel
def t19525 : CertTree := (.dual 9999 [(588,p 0x2eb96941324e62268a41852082902),(588,p 0x2eb94941120e61a58841842082102),(589,p 0x2e99294111ce61a2108),(588,p 0x2e4a521ce71a2108),(588,p 0x2e4a521ce7162108)] [])
theorem t19525_ok : checkTreeNode 12 85 8 [4,1,7,0,0,6,0,2,0,0,3] [] [] t19525 = true := by
  decide +kernel
def t19524 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t19524_ok : checkTreeNode 12 85 8 [4,1,0,0,0,6,0,2,0,0,3] [7] [] t19524 = true := by
  decide +kernel
def t19523 : CertTree := (.branch false t39331 [(2,t39332),(3,t39333),(5,t39334),(6,t39335),(8,t39336)])
theorem t19523_ok : checkTreeNode 12 85 8 [4,1,0,0,6,0,0,2,0,7,3] [] [] t19523 = true := by
  dsimp only [t19523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39331_ok,t39332_ok,t39333_ok,t39334_ok,t39335_ok,t39336_ok]
  decide +kernel
def t19522 : CertTree := (.dual 9999 [(714,p 0x2e5a922d482e992628f34618828c2),(715,p 0x2e5a9229482268c628b1c318818c2)] [])
theorem t19522_ok : checkTreeNode 12 85 8 [4,1,0,0,6,0,0,2,7,0,3] [] [] t19522 = true := by
  decide +kernel
def t19521 : CertTree := (.dual 10000 [(833,p 0x2eb96940a49c890628d2c518828c2),(417,p 0x2eb96940a49c890628d24418820c2),(1250,p 0xa528318c)] [])
theorem t19521_ok : checkTreeNode 12 85 8 [4,1,0,0,6,0,7,2,0,0,3] [] [] t19521 = true := by
  decide +kernel
def t19520 : CertTree := (.dual 10001 [(417,p 0x2eb96941724e610728d2c518820c2),(833,p 0x2eb96941320e610728d2c518820c2)] [])
theorem t19520_ok : checkTreeNode 12 85 8 [4,1,0,0,6,7,0,2,0,0,3] [] [] t19520 = true := by
  decide +kernel
def t19519 : CertTree := (.dual 10002 [(67,p 0x2eb9694174c8314398834618830c2),(671,p 0x2eb9694174c8314398834518828c2),(67,p 0x2eb9694154c8314398834518828c2),(202,p 0x2eb96941344731431882c518828c2),(604,p 0x5494a4318c)] [])
theorem t19519_ok : checkTreeNode 12 85 8 [4,1,0,7,6,0,0,2,0,0,3] [] [] t19519 = true := by
  decide +kernel
def t19518 : CertTree := (.dual 10000 [(1111,p 0x2eb96941344831468a41852082902),(556,p 0x174c94a089a318a),(1111,p 0x1725291e318c)] [])
theorem t19518_ok : checkTreeNode 12 85 8 [4,1,7,0,6,0,0,2,0,0,3] [] [] t19518 = true := by
  decide +kernel
def t19517 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t19517_ok : checkTreeNode 12 85 8 [4,1,0,0,6,0,0,2,0,0,3] [7] [] t19517 = true := by
  decide +kernel
def t8968 : CertTree := (.branch false t19531 [(2,t19532),(3,t19533),(4,t19534),(5,t19535),(6,t19536),(8,t19537)])
theorem t8968_ok : checkTreeNode 12 85 7 [4,1,0,0,0,0,0,2,0,6,3] [] [] t8968 = true := by
  dsimp only [t8968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19531_ok,t19532_ok,t19533_ok,t19534_ok,t19535_ok,t19536_ok,t19537_ok]
  decide +kernel
def t8967 : CertTree := (.dual 9997 [(370,p 0x5cb5245a9055344d2c418820c2),(741,p 0x5cb5245a904d13cd2c418820c2),(370,p 0x5cb5245a904d13cd24418820c2),(371,p 0x294a1a294a)] [])
theorem t8967_ok : checkTreeNode 12 85 7 [4,1,0,0,0,0,0,2,6,0,3] [] [] t8967 = true := by
  decide +kernel
def t8966 : CertTree := (.dual 10001 [(455,p 0x5d72d2816939544f34518828c2),(454,p 0x5d72d2816939344f2c518828c2),(455,p 0xb92948f2c91c318818c2)] [])
theorem t8966_ok : checkTreeNode 12 85 7 [4,1,0,0,0,0,6,2,0,0,3] [] [] t8966 = true := by
  decide +kernel
def t8965 : CertTree := (.branch false t19524 [(2,t19525),(3,t19526),(4,t19527),(6,t19528),(8,t19529),(9,t19530)])
theorem t8965_ok : checkTreeNode 12 85 7 [4,1,0,0,0,6,0,2,0,0,3] [] [] t8965 = true := by
  dsimp only [t8965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19524_ok,t19525_ok,t19526_ok,t19527_ok,t19528_ok,t19529_ok,t19530_ok]
  decide +kernel
def t8964 : CertTree := (.branch false t19517 [(2,t19518),(3,t19519),(5,t19520),(6,t19521),(8,t19522),(9,t19523)])
theorem t8964_ok : checkTreeNode 12 85 7 [4,1,0,0,6,0,0,2,0,0,3] [] [] t8964 = true := by
  dsimp only [t8964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19517_ok,t19518_ok,t19519_ok,t19520_ok,t19521_ok,t19522_ok,t19523_ok]
  decide +kernel
def t8963 : CertTree := (.dual 10000 [(323,p 0x5d72d282e9a2414834618828c2),(322,p 0x5d72d28268a231482c518820c2),(645,p 0x5d72d282689e314824418820c2)] [])
theorem t8963_ok : checkTreeNode 12 85 7 [4,1,0,6,0,0,0,2,0,0,3] [] [] t8963 = true := by
  decide +kernel
def t8962 : CertTree := (.dual 9998 [(227,p 0x5d72d28269a268a41852082902),(909,p 0x5d72d282689e68a41842082102),(909,p 0x5d325282269a2108),(682,p 0x2d4a1e6962108)] [])
theorem t8962_ok : checkTreeNode 12 85 7 [4,1,6,0,0,0,0,2,0,0,3] [] [] t8962 = true := by
  decide +kernel
def t8961 : CertTree := (.dual 48 [(2,p 0xbae5a505d344f34518828c2),(1,p 0xbae5a504d13cd2c418820c2),(2,p 0xbae5a504513cd24418820c2),(3,p 0x2e5a5244f34b1c318818c2),(1,p 0x2d4a1e6962108)] [])
theorem t8961_ok : checkTreeNode 12 85 7 [4,1,0,0,0,0,0,2,0,0,3] [6] [] t8961 = true := by
  decide +kernel
def t3388 : CertTree := (.branch false t8961 [(2,t8962),(3,t8963),(4,t8964),(5,t8965),(6,t8966),(8,t8967),(9,t8968)])
theorem t3388_ok : checkTreeNode 12 85 6 [4,1,0,0,0,0,0,2,0,0,3] [] [] t3388 = true := by
  dsimp only [t3388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8961_ok,t8962_ok,t8963_ok,t8964_ok,t8965_ok,t8966_ok,t8967_ok,t8968_ok]
  decide +kernel
def t1004 : CertTree := (.dual 10003 [(455,p 0x5cb4a0aa289a58a3109),(454,p 0x5cb4a09a289a58a3109),(455,p 0x5cb4a09a289a4883109),(454,p 0xc6305),(3637,p 0x3)] [])
theorem t1004_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,0,2,0,4,3] [] [] t1004 = true := by
  decide +kernel
def t1003 : CertTree := (.dual 48 [(2,p 0xb96a48b520ba689e68a310b),(1,p 0xb96a48b5209a279a5883109),(2,p 0xb96a48b5208a279a4883109),(3,p 0x5cb52489e6963863107),(1,p 0xb52879a5884205),(15,p 0x3)] [])
theorem t1003_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,0,2,4,0,3] [] [] t1003 = true := by
  decide +kernel
def t1002 : CertTree := (.dual 9999 [(109,p 0xbae5a502d272a89e68a310b),(656,p 0xbae5a502d272689e68a310b),(109,p 0xbae5a502d272689a5883109),(55,p 0xbae5a5025272279a5883109),(109,p 0xbae5a502527227924883109),(164,p 0x5a944452943863107),(4590,p 0x3)] [])
theorem t1002_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,4,2,0,0,3] [] [] t1002 = true := by
  decide +kernel
def t1001 : CertTree := (.dual 10004 [(233,p 0xbae5a505cb3989a268c310d),(116,p 0xbae5a504c939889a68c3109),(232,p 0xbae5a5044839889a4883109),(466,p 0xbae5a5044839879a4883109),(232,p 0xbae5a5044839879a4883107),(233,p 0xba64a504473986923863107),(930,p 0x14a505)] [])
theorem t1001_ok : checkTreeNode 12 85 5 [0,1,0,0,0,4,0,2,0,0,3] [] [] t1001 = true := by
  decide +kernel
def t1000 : CertTree := (.dual 10003 [(1429,p 0xbae5a504d120c51a58a3107),(1428,p 0x14a503)] [])
theorem t1000_ok : checkTreeNode 12 85 5 [0,1,0,0,4,0,0,2,0,0,3] [] [] t1000 = true := by
  decide +kernel
def t999 : CertTree := (.dual 10000 [(606,p 0xbae5a505d344829068a310b),(303,p 0xbae5a504d13462905883109),(303,p 0xbae5a504513462904883109),(303,p 0x2d4a0c6305),(455,p 0x16a503)] [])
theorem t999_ok : checkTreeNode 12 85 5 [0,1,0,4,0,0,0,2,0,0,3] [] [] t999 = true := by
  decide +kernel
def t998 : CertTree := (.dual 9998 [(444,p 0xbae5a504d144d18830a4109),(889,p 0xbae5a504d144b1483084109),(111,p 0xbae5a5045134b1483084109),(223,p 0x2d4a1e68a5287),(444,p 0x2d4a0c6303)] [])
theorem t998_ok : checkTreeNode 12 85 5 [0,1,4,0,0,0,0,2,0,0,3] [] [] t998 = true := by
  decide +kernel
def t997 : CertTree := (.advance 0 2 t3388)
theorem t997_ok : checkTreeNode 12 85 5 [4,1,0,0,0,0,0,2,0,0,3] [] [] t997 = true := by
  dsimp only [t997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3388_ok]
  decide +kernel
def t996 : CertTree := (.dual 48 [(2,p 0x175cb4a0ba689e68a310b),(1,p 0x175cb4a09a279a5883109),(2,p 0x175cb4a08a279a4883109),(3,p 0x5cb4a489e6963863107),(1,p 0xb52879a5884205),(15,p 0x3)] [])
theorem t996_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,0,2,0,0,3] [4] [] t996 = true := by
  decide +kernel
def t210 : CertTree := (.branch false t996 [(0,t997),(2,t998),(3,t999),(4,t1000),(5,t1001),(6,t1002),(8,t1003),(9,t1004)])
theorem t210_ok : checkTreeNode 12 85 4 [0,1,0,0,0,0,0,2,0,0,3] [] [] t210 = true := by
  dsimp only [t210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t996_ok,t997_ok,t998_ok,t999_ok,t1000_ok,t1001_ok,t1002_ok,t1003_ok,t1004_ok]
  decide +kernel
def t209 : CertTree := (.dual 10003 [(455,p 0x2e5ad45cb4a0aa289a58a3109),(454,p 0x2e5ad45cb4a09a289a58a3109),(455,p 0x2e5ad45cb4a09a289a4883109),(454,p 0x172d6a0c6305),(3637,p 0x16b583)] [])
theorem t209_ok : checkTreeNode 12 85 4 [0,1,0,0,0,0,0,2,0,3,0] [] [] t209 = true := by
  decide +kernel
def t208 : CertTree := (.dual 48 [(2,p 0x2eb96a48b520ba689e68a310b),(1,p 0x2eb96a48b5209a279a5883109),(2,p 0x2eb96a48b5208a279a4883109),(3,p 0x175cb52489e6963863107),(1,p 0x5cb52879a5884205),(15,p 0x16b583)] [])
theorem t208_ok : checkTreeNode 12 85 4 [0,1,0,0,0,0,0,2,3,0,0] [] [] t208 = true := by
  decide +kernel
def t207 : CertTree := (.dual 9999 [(109,p 0x2ebae5a502d272a89e68a310b),(656,p 0x2ebae5a502d272689e68a310b),(109,p 0x2ebae5a502d272689a5883109),(55,p 0x2ebae5a5025272279a5883109),(109,p 0x2ebae5a502527227924883109),(164,p 0x2e5a944452943863107),(4590,p 0x16b583)] [])
theorem t207_ok : checkTreeNode 12 85 4 [0,1,0,0,0,0,3,2,0,0,0] [] [] t207 = true := by
  decide +kernel
def t206 : CertTree := (.dual 10000 [(30,p 0x2ebae5a505cb398ba28903111),(149,p 0x2ebae5a505cb398ba268c310d),(29,p 0x2ebae5a505cb398aa268c310d),(1151,p 0x2ebae5a5044839879a4883109),(139,p 0x5cb52889073062943863107),(139,p 0x172d4a0c5285),(3393,p 0x16b583)] [])
theorem t206_ok : checkTreeNode 12 85 4 [0,1,0,0,0,3,0,2,0,0,0] [] [] t206 = true := by
  decide +kernel
def t205 : CertTree := (.dual 10000 [(345,p 0x2ebae5a505d120c51a68a310b),(345,p 0x2ebae5a5055120c51a58a310b),(689,p 0x2ebae5a5045120c51a5863107),(690,p 0xb94a503),(3448,p 0x16b583)] [])
theorem t205_ok : checkTreeNode 12 85 4 [0,1,0,0,3,0,0,2,0,0,0] [] [] t205 = true := by
  decide +kernel
def t204 : CertTree := (.dual 9999 [(333,p 0x2ebae5a505d344729068a310b),(667,p 0x2ebae5a504d13c62905883109),(333,p 0x2ebae5a504513c62904883109),(667,p 0x172d4a1e68a5285),(3000,p 0x16b583)] [])
theorem t204_ok : checkTreeNode 12 85 4 [0,1,0,3,0,0,0,2,0,0,0] [] [] t204 = true := by
  decide +kernel
def t203 : CertTree := (.dual 48 [(2,p 0x2ebae5a505d344f18830a410b),(1,p 0x2ebae5a504d13cd1483084109),(2,p 0x2ebae5a504513cd1083084109),(3,p 0x175cb4a489e68a4207),(1,p 0x5cb52879a5884205),(15,p 0x16b583)] [])
theorem t203_ok : checkTreeNode 12 85 4 [0,1,3,0,0,0,0,2,0,0,0] [] [] t203 = true := by
  decide +kernel
def t202 : CertTree := (.dual 10000 [(833,p 0x2ebae5a5055144d2c518828c2),(417,p 0x2ebae5a5055144d24418820c2),(1250,p 0x5ca528318c),(3750,p 0x5ad6)] [])
theorem t202_ok : checkTreeNode 12 85 4 [3,1,0,0,0,0,0,2,0,0,0] [] [] t202 = true := by
  decide +kernel
def t201 : CertTree := (.dual 48 [(2,p 0x5d75cb4a0ba689e68a310b),(1,p 0x5d75cb4a09a279a5883109),(2,p 0x5d75cb4a08a279a4883109),(3,p 0x175cb4a489e6963863107),(1,p 0x5cb52879a5884205),(15,p 0x16b583)] [])
theorem t201_ok : checkTreeNode 12 85 4 [0,1,0,0,0,0,0,2,0,0,0] [3] [] t201 = true := by
  decide +kernel
def t36 : CertTree := (.dual 10000 [(117,p 0x5d75d72d072689e39062cb),(430,p 0x5d75d72d072689e31062cb),(117,p 0x5d75d72d072289e31062cb),(78,p 0x5d75d72d07227962906249),(860,p 0x5d75d121071e69221061c7),(195,p 0x5d74d121071e59221061c7),(234,p 0xb94a503),(2969,p 0x16b583)] [])
theorem t36_ok : checkTreeNode 12 85 3 [0,0,1,0,0,0,2,0,0,0,0] [] [] t36 = true := by
  decide +kernel
def t35 : CertTree := (.dual 10000 [(769,p 0x5d75d74c839889a3106249),(385,p 0x5d75d744839879a2106249),(384,p 0x5d75d144839879221061c7),(385,p 0x5d75d13c739869221061c7),(3077,p 0x16b583)] [])
theorem t35_ok : checkTreeNode 12 85 3 [0,0,1,0,0,2,0,0,0,0,0] [] [] t35 = true := by
  decide +kernel
def t34 : CertTree := (.dual 10000 [(588,p 0x5d75d75d320c51e31062cb),(294,p 0x5d75d755120c51a31062cb),(147,p 0x5d75d144f1cc51629061c7),(368,p 0xbaeba279a318a1c7),(221,p 0xbae9a279a318a1c7),(735,p 0xb94a503),(2647,p 0x16b583)] [])
theorem t34_ok : checkTreeNode 12 85 3 [0,0,1,0,2,0,0,0,0,0,0] [] [] t34 = true := by
  decide +kernel
def t33 : CertTree := (.dual 48 [(2,p 0x5d75d75d344729031462cb),(1,p 0x5d75d74d13c62902946249),(2,p 0x2ebaeba289e3148249),(3,p 0x2ebae8a279a29481c7),(1,p 0x172d4a2279a294a145),(15,p 0x16b583)] [])
theorem t33_ok : checkTreeNode 12 85 3 [0,0,1,2,0,0,0,0,0,0,0] [] [] t33 = true := by
  decide +kernel
def t32 : CertTree := (.dual 10002 [(55,p 0x5d75d75d344f18830c410d),(164,p 0x5d75d75d344f18830a410b),(54,p 0x5d75d74d144d18830a410b),(765,p 0x5d75d74d13cd1483084109),(55,p 0x5d75d54513cd1483084109),(492,p 0xbaeba289e68a4207),(218,p 0xbae9a279e5884207),(110,p 0x2eba689e78a5287),(218,p 0x5cb52889e68a5285),(2405,p 0x16b583)] [])
theorem t32_ok : checkTreeNode 12 85 3 [0,2,1,0,0,0,0,0,0,0,0] [] [] t32 = true := by
  decide +kernel
def t30 : CertTree := (.dual 48 [(2,p 0xbaebaeba689e31062cb),(1,p 0xbaebae9a279a2906249),(2,p 0xbaebae8a279a2106249),(3,p 0x2ebae8a279a29081c7),(1,p 0x5cb52889e6962108145),(15,p 0x16b583)] [])
theorem t30_ok : checkTreeNode 12 85 3 [0,0,1,0,0,0,0,0,0,0,0] [2] [] t30 = true := by
  decide +kernel
def t26 : CertTree := (.branch false t201 [(0,t202),(2,t203),(3,t204),(4,t205),(5,t206),(6,t207),(8,t208),(9,t209),(10,t210)])
theorem t26_ok : checkTreeNode 12 85 3 [0,1,0,0,0,0,0,2,0,0,0] [] [] t26 = true := by
  dsimp only [t26, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201_ok,t202_ok,t203_ok,t204_ok,t205_ok,t206_ok,t207_ok,t208_ok,t209_ok,t210_ok]
  decide +kernel
def t21 : CertTree := (.dual 10002 [(55,p 0x5d75d75d344f18830c410d),(164,p 0x5d75d75d344f18830a410b),(54,p 0x5d75d74d144d18830a410b),(765,p 0x5d75d74d13cd1483084109),(55,p 0x5d75d54513cd1483084109),(492,p 0xbaeba289e68a4207),(218,p 0xbae9a279e5884207),(110,p 0x2eba689e78a5287),(218,p 0x5cb52889e68a5285),(2405,p 0x16b583)] [])
theorem t21_ok : checkTreeNode 12 85 3 [0,1,2,0,0,0,0,0,0,0,0] [] [] t21 = true := by
  decide +kernel
def t19 : CertTree := (.dual 48 [(2,p 0xbaebaeba689e68a310b),(1,p 0xbaebae9a279a5883109),(2,p 0xbaebae8a279a4883109),(3,p 0xbaeba289e6963863107),(1,p 0x172d4a2279a5884205),(15,p 0x16b583)] [])
theorem t19_ok : checkTreeNode 12 85 3 [0,1,0,0,0,0,0,0,0,0,0] [2] [] t19 = true := by
  decide +kernel
def t8 : CertTree := (.dual 48 [(2,p 0xbaebaeba689e6962882),(1,p 0xbaebae9a279a5922082),(2,p 0xbaebae8a279a4922082),(3,p 0xbaeba289e69638e1882),(1,p 0x2e5a9444f34b10840a1082),(15,p 0x5ad6)] [])
theorem t8_ok : checkTreeNode 12 85 3 [1,0,0,0,0,0,0,0,0,0,0] [2] [] t8 = true := by
  decide +kernel
def t1 : CertTree := (.dual 48 [(2,p 0x175d75d74d13cd2cb),(1,p 0x175d75d344f34b249),(2,p 0x175d75d144f349249),(3,p 0x175d74513cd2c71c7),(1,p 0x5cb52889e6962108145),(15,p 0x16b583)] [])
theorem t1_ok : checkTreeNode 12 85 2 [0,0,0,0,0,0,0,0,0,0,0] [1] [] t1 = true := by
  decide +kernel
end Pure12L85
