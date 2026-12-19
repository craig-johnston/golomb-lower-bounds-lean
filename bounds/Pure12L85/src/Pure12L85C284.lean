import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t205023 : CertTree := (.conflictDup 5 7 8 11)
theorem t205023_ok : checkTreeNode 12 85 15 [1,6,0,3,10,5,14,4,8,9,2] [] [] t205023 = true := by
  decide +kernel
def t205022 : CertTree := (.conflictDup 2 4 8 10)
theorem t205022_ok : checkTreeNode 12 85 15 [1,6,14,3,10,5,0,4,8,9,2] [] [] t205022 = true := by
  decide +kernel
def t205021 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t205021_ok : checkTreeNode 12 85 15 [1,6,0,3,10,5,0,4,8,9,2] [14] [] t205021 = true := by
  decide +kernel
def t194098 : CertTree := (.conflictDup 1 4 8 10)
theorem t194098_ok : checkTreeNode 12 85 14 [1,6,12,3,0,11,5,4,13,8,2] [] [] t194098 = true := by
  decide +kernel
def t194097 : CertTree := (.conflictDup 3 5 5 7)
theorem t194097_ok : checkTreeNode 12 85 14 [1,6,12,3,13,11,5,4,0,8,2] [] [] t194097 = true := by
  decide +kernel
def t194096 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t194096_ok : checkTreeNode 12 85 14 [1,6,12,3,0,11,5,4,0,8,2] [13] [] t194096 = true := by
  decide +kernel
def t194095 : CertTree := (.conflictDup 3 6 6 8)
theorem t194095_ok : checkTreeNode 12 85 14 [1,6,0,3,9,5,13,4,11,8,2] [] [] t194095 = true := by
  decide +kernel
def t194094 : CertTree := (.conflictDup 1 3 8 10)
theorem t194094_ok : checkTreeNode 12 85 14 [1,6,13,3,9,5,0,4,11,8,2] [] [] t194094 = true := by
  decide +kernel
def t194093 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t194093_ok : checkTreeNode 12 85 14 [1,6,0,3,9,5,0,4,11,8,2] [13] [] t194093 = true := by
  decide +kernel
def t194092 : CertTree := (.branch false t205021 [(2,t205022),(6,t205023)])
theorem t194092_ok : checkTreeNode 12 85 14 [1,6,0,3,10,5,0,4,8,9,2] [] [] t194092 = true := by
  dsimp only [t194092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205021_ok,t205022_ok,t205023_ok]
  decide +kernel
def t194091 : CertTree := (.conflictDup 5 7 7 11)
theorem t194091_ok : checkTreeNode 12 85 14 [1,6,0,3,5,12,13,4,10,9,2] [] [] t194091 = true := by
  decide +kernel
def t194090 : CertTree := (.conflictDup 2 5 8 11)
theorem t194090_ok : checkTreeNode 12 85 14 [1,6,13,3,5,12,0,4,10,9,2] [] [] t194090 = true := by
  decide +kernel
def t194089 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t194089_ok : checkTreeNode 12 85 14 [1,6,0,3,5,12,0,4,10,9,2] [13] [] t194089 = true := by
  decide +kernel
def t172382 : CertTree := (.conflictDup 5 8 8 10)
theorem t172382_ok : checkTreeNode 12 85 13 [1,6,0,3,0,11,5,4,12,8,2] [] [] t172382 = true := by
  decide +kernel
def t172381 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t172381_ok : checkTreeNode 12 85 13 [1,6,0,3,12,11,5,4,0,8,2] [] [] t172381 = true := by
  decide +kernel
def t172380 : CertTree := (.branch false t194096 [(4,t194097),(8,t194098)])
theorem t172380_ok : checkTreeNode 12 85 13 [1,6,12,3,0,11,5,4,0,8,2] [] [] t172380 = true := by
  dsimp only [t172380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194096_ok,t194097_ok,t194098_ok]
  decide +kernel
def t172379 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t172379_ok : checkTreeNode 12 85 13 [1,6,0,3,0,11,5,4,0,8,2] [12] [] t172379 = true := by
  decide +kernel
def t172378 : CertTree := (.conflictDup 1 4 8 10)
theorem t172378_ok : checkTreeNode 12 85 13 [1,6,11,3,0,0,5,4,12,8,2] [] [] t172378 = true := by
  decide +kernel
def t172377 : CertTree := (.conflictDup 0 4 5 8)
theorem t172377_ok : checkTreeNode 12 85 13 [1,6,11,3,0,12,5,4,0,8,2] [] [] t172377 = true := by
  decide +kernel
def t172376 : CertTree := (.dual 10000 [(556,p 0xb96940b49c89062883103186),(555,p 0x5cb4a05a4e4483143988)] [])
theorem t172376_ok : checkTreeNode 12 85 13 [1,6,11,3,12,0,5,4,0,8,2] [] [] t172376 = true := by
  decide +kernel
def t172375 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t172375_ok : checkTreeNode 12 85 13 [1,6,11,3,0,0,5,4,0,8,2] [12] [] t172375 = true := by
  decide +kernel
def t172374 : CertTree := (.branch false t194093 [(2,t194094),(6,t194095)])
theorem t172374_ok : checkTreeNode 12 85 13 [1,6,0,3,9,5,0,4,11,8,2] [] [] t172374 = true := by
  dsimp only [t172374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194093_ok,t194094_ok,t194095_ok]
  decide +kernel
def t172373 : CertTree := (.advance 3 5 t194092)
theorem t172373_ok : checkTreeNode 12 85 13 [1,6,0,3,10,5,0,4,8,9,2] [] [] t172373 = true := by
  dsimp only [t172373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194092_ok]
  decide +kernel
def t172372 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t172372_ok : checkTreeNode 12 85 13 [1,6,0,3,5,0,12,4,10,9,2] [] [] t172372 = true := by
  decide +kernel
def t172371 : CertTree := (.branch false t194089 [(2,t194090),(6,t194091)])
theorem t172371_ok : checkTreeNode 12 85 13 [1,6,0,3,5,12,0,4,10,9,2] [] [] t172371 = true := by
  dsimp only [t172371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194089_ok,t194090_ok,t194091_ok]
  decide +kernel
def t172370 : CertTree := (.conflictDup 1 4 8 11)
theorem t172370_ok : checkTreeNode 12 85 13 [1,6,12,3,5,0,0,4,10,9,2] [] [] t172370 = true := by
  decide +kernel
def t172369 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t172369_ok : checkTreeNode 12 85 13 [1,6,0,3,5,0,0,4,10,9,2] [12] [] t172369 = true := by
  decide +kernel
def t137848 : CertTree := (.dual 10003 [(357,p 0x9a231482c418820c2),(1072,p 0x89e31482c418820c2),(357,p 0x1a314a),(357,p 0x294a)] [])
theorem t137848_ok : checkTreeNode 12 85 12 [1,6,0,3,0,0,5,4,11,8,2] [] [] t137848 = true := by
  decide +kernel
def t137847 : CertTree := (.branch false t172379 [(2,t172380),(4,t172381),(8,t172382)])
theorem t137847_ok : checkTreeNode 12 85 12 [1,6,0,3,0,11,5,4,0,8,2] [] [] t137847 = true := by
  dsimp only [t137847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172379_ok,t172380_ok,t172381_ok,t172382_ok]
  decide +kernel
def t137846 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e4c8314418834518828c2),(1,p 0x5cb4a05a4e4c831439882c518828c2)] [])
theorem t137846_ok : checkTreeNode 12 85 12 [1,6,0,3,11,0,5,4,0,8,2] [] [] t137846 = true := by
  decide +kernel
def t137845 : CertTree := (.branch false t172375 [(4,t172376),(5,t172377),(8,t172378)])
theorem t137845_ok : checkTreeNode 12 85 12 [1,6,11,3,0,0,5,4,0,8,2] [] [] t137845 = true := by
  dsimp only [t137845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172375_ok,t172376_ok,t172377_ok,t172378_ok]
  decide +kernel
def t137844 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t137844_ok : checkTreeNode 12 85 12 [1,6,0,3,0,0,5,4,0,8,2] [11] [] t137844 = true := by
  decide +kernel
def t137843 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t137843_ok : checkTreeNode 12 85 12 [1,6,0,3,0,8,5,4,11,10,2] [] [] t137843 = true := by
  decide +kernel
def t137842 : CertTree := (.dual 11 [(1,p 0xb96940b49c524c3c518828c2)] [])
theorem t137842_ok : checkTreeNode 12 85 12 [1,6,0,3,11,8,5,4,0,10,2] [] [] t137842 = true := by
  decide +kernel
def t137841 : CertTree := (.conflictDup 1 3 5 8)
theorem t137841_ok : checkTreeNode 12 85 12 [1,6,11,3,0,8,5,4,0,10,2] [] [] t137841 = true := by
  decide +kernel
def t137840 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137840_ok : checkTreeNode 12 85 12 [1,6,0,3,0,8,5,4,0,10,2] [11] [] t137840 = true := by
  decide +kernel
def t137839 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t137839_ok : checkTreeNode 12 85 12 [1,0,7,3,0,5,9,4,11,6,2] [] [] t137839 = true := by
  decide +kernel
def t137838 : CertTree := (.conflictDup 3 5 5 7)
theorem t137838_ok : checkTreeNode 12 85 12 [1,0,7,3,11,5,9,4,0,6,2] [] [] t137838 = true := by
  decide +kernel
def t137837 : CertTree := (.conflictDup 1 3 5 8)
theorem t137837_ok : checkTreeNode 12 85 12 [1,11,7,3,0,5,9,4,0,6,2] [] [] t137837 = true := by
  decide +kernel
def t137836 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t137836_ok : checkTreeNode 12 85 12 [1,0,7,3,0,5,9,4,0,6,2] [11] [] t137836 = true := by
  decide +kernel
def t137835 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t137835_ok : checkTreeNode 12 85 12 [1,6,0,3,0,5,11,4,9,8,2] [] [] t137835 = true := by
  decide +kernel
def t137834 : CertTree := (.conflictDup 3 6 8 11)
theorem t137834_ok : checkTreeNode 12 85 12 [1,6,0,3,11,5,0,4,9,8,2] [] [] t137834 = true := by
  decide +kernel
def t137833 : CertTree := (.conflictDup 1 3 8 10)
theorem t137833_ok : checkTreeNode 12 85 12 [1,6,11,3,0,5,0,4,9,8,2] [] [] t137833 = true := by
  decide +kernel
def t137832 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137832_ok : checkTreeNode 12 85 12 [1,6,0,3,0,5,0,4,9,8,2] [11] [] t137832 = true := by
  decide +kernel
def t137831 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t137831_ok : checkTreeNode 12 85 12 [1,6,0,3,0,5,9,4,11,8,2] [] [] t137831 = true := by
  decide +kernel
def t137830 : CertTree := (.conflictDup 3 5 5 7)
theorem t137830_ok : checkTreeNode 12 85 12 [1,6,0,3,11,5,9,4,0,8,2] [] [] t137830 = true := by
  decide +kernel
def t137829 : CertTree := (.conflictDup 0 3 5 8)
theorem t137829_ok : checkTreeNode 12 85 12 [1,6,11,3,0,5,9,4,0,8,2] [] [] t137829 = true := by
  decide +kernel
def t137828 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t137828_ok : checkTreeNode 12 85 12 [1,6,0,3,0,5,9,4,0,8,2] [11] [] t137828 = true := by
  decide +kernel
def t137827 : CertTree := (.advance 3 5 t172374)
theorem t137827_ok : checkTreeNode 12 85 12 [1,6,0,3,9,5,0,4,11,8,2] [] [] t137827 = true := by
  dsimp only [t137827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172374_ok]
  decide +kernel
def t137826 : CertTree := (.dual 13 [(1,p 0x172d2816938b4984a4a3c618830c2)] [])
theorem t137826_ok : checkTreeNode 12 85 12 [1,6,0,3,9,5,11,4,0,8,2] [] [] t137826 = true := by
  decide +kernel
def t137825 : CertTree := (.conflictDup 2 4 4 6)
theorem t137825_ok : checkTreeNode 12 85 12 [1,6,11,3,9,5,0,4,0,8,2] [] [] t137825 = true := by
  decide +kernel
def t137824 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t137824_ok : checkTreeNode 12 85 12 [1,6,0,3,9,5,0,4,0,8,2] [11] [] t137824 = true := by
  decide +kernel
def t137823 : CertTree := (.advance 7 9 t172373)
theorem t137823_ok : checkTreeNode 12 85 12 [1,6,0,3,10,5,0,4,8,9,2] [] [] t137823 = true := by
  dsimp only [t137823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172373_ok]
  decide +kernel
def t137822 : CertTree := (.branch false t172369 [(2,t172370),(5,t172371),(6,t172372)])
theorem t137822_ok : checkTreeNode 12 85 12 [1,6,0,3,5,0,0,4,10,9,2] [] [] t137822 = true := by
  dsimp only [t137822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172369_ok,t172370_ok,t172371_ok,t172372_ok]
  decide +kernel
def t99282 : CertTree := (.branch false t137844 [(2,t137845),(4,t137846),(5,t137847),(8,t137848)])
theorem t99282_ok : checkTreeNode 12 85 11 [1,6,0,3,0,0,5,4,0,8,2] [] [] t99282 = true := by
  dsimp only [t99282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137844_ok,t137845_ok,t137846_ok,t137847_ok,t137848_ok]
  decide +kernel
def t99281 : CertTree := (.branch false t137840 [(2,t137841),(4,t137842),(8,t137843)])
theorem t99281_ok : checkTreeNode 12 85 11 [1,6,0,3,0,8,5,4,0,10,2] [] [] t99281 = true := by
  dsimp only [t99281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137840_ok,t137841_ok,t137842_ok,t137843_ok]
  decide +kernel
def t99280 : CertTree := (.dual 10002 [(153,p 0xb96a48b5205a8e2d462649483c618830c2),(229,p 0xb96a48b5205a8e29462241482c418820c2),(1068,p 0x2e5a922d481e314824418820c2)] [])
theorem t99280_ok : checkTreeNode 12 85 11 [1,6,0,3,0,8,5,4,10,0,2] [] [] t99280 = true := by
  decide +kernel
def t99279 : CertTree := (.conflictDup 3 5 5 7)
theorem t99279_ok : checkTreeNode 12 85 11 [1,6,0,3,10,8,5,4,0,0,2] [] [] t99279 = true := by
  decide +kernel
def t99278 : CertTree := (.conflictDup 0 3 5 8)
theorem t99278_ok : checkTreeNode 12 85 11 [1,6,10,3,0,8,5,4,0,0,2] [] [] t99278 = true := by
  decide +kernel
def t99277 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t99277_ok : checkTreeNode 12 85 11 [1,6,0,3,0,8,5,4,0,0,2] [10] [] t99277 = true := by
  decide +kernel
def t99276 : CertTree := (.branch false t137836 [(1,t137837),(4,t137838),(8,t137839)])
theorem t99276_ok : checkTreeNode 12 85 11 [1,0,7,3,0,5,9,4,0,6,2] [] [] t99276 = true := by
  dsimp only [t99276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137836_ok,t137837_ok,t137838_ok,t137839_ok]
  decide +kernel
def t99275 : CertTree := (.branch false t137832 [(2,t137833),(4,t137834),(6,t137835)])
theorem t99275_ok : checkTreeNode 12 85 11 [1,6,0,3,0,5,0,4,9,8,2] [] [] t99275 = true := by
  dsimp only [t99275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137832_ok,t137833_ok,t137834_ok,t137835_ok]
  decide +kernel
def t99274 : CertTree := (.branch false t137828 [(2,t137829),(4,t137830),(8,t137831)])
theorem t99274_ok : checkTreeNode 12 85 11 [1,6,0,3,0,5,9,4,0,8,2] [] [] t99274 = true := by
  dsimp only [t99274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137828_ok,t137829_ok,t137830_ok,t137831_ok]
  decide +kernel
def t99273 : CertTree := (.branch false t137824 [(2,t137825),(6,t137826),(8,t137827)])
theorem t99273_ok : checkTreeNode 12 85 11 [1,6,0,3,9,5,0,4,0,8,2] [] [] t99273 = true := by
  dsimp only [t99273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137824_ok,t137825_ok,t137826_ok,t137827_ok]
  decide +kernel
def t99272 : CertTree := (.conflictDup 5 8 8 11)
theorem t99272_ok : checkTreeNode 12 85 11 [1,6,0,3,0,5,10,4,8,9,2] [] [] t99272 = true := by
  decide +kernel
def t99271 : CertTree := (.advance 9 11 t137823)
theorem t99271_ok : checkTreeNode 12 85 11 [1,6,0,3,10,5,0,4,8,9,2] [] [] t99271 = true := by
  dsimp only [t99271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137823_ok]
  decide +kernel
def t99270 : CertTree := (.conflictDup 1 4 8 11)
theorem t99270_ok : checkTreeNode 12 85 11 [1,6,10,3,0,5,0,4,8,9,2] [] [] t99270 = true := by
  decide +kernel
def t99269 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t99269_ok : checkTreeNode 12 85 11 [1,6,0,3,0,5,0,4,8,9,2] [10] [] t99269 = true := by
  decide +kernel
def t99268 : CertTree := (.dual 10003 [(357,p 0x2239482c418820c2),(1072,p 0x1e31482c418820c2),(357,p 0x162948)] [])
theorem t99268_ok : checkTreeNode 12 85 11 [1,6,0,3,0,5,8,4,10,9,2] [] [] t99268 = true := by
  decide +kernel
def t99267 : CertTree := (.conflictDup 3 5 5 7)
theorem t99267_ok : checkTreeNode 12 85 11 [1,6,0,3,10,5,8,4,0,9,2] [] [] t99267 = true := by
  decide +kernel
def t99266 : CertTree := (.conflictDup 0 3 5 8)
theorem t99266_ok : checkTreeNode 12 85 11 [1,6,10,3,0,5,8,4,0,9,2] [] [] t99266 = true := by
  decide +kernel
def t99265 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t99265_ok : checkTreeNode 12 85 11 [1,6,0,3,0,5,8,4,0,9,2] [10] [] t99265 = true := by
  decide +kernel
def t99264 : CertTree := (.advance 9 11 t137822)
theorem t99264_ok : checkTreeNode 12 85 11 [1,6,0,3,5,0,0,4,10,9,2] [] [] t99264 = true := by
  dsimp only [t99264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137822_ok]
  decide +kernel
def t99263 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t99263_ok : checkTreeNode 12 85 11 [1,6,0,3,5,0,10,4,0,9,2] [] [] t99263 = true := by
  decide +kernel
def t99262 : CertTree := (.dual 20 [(1,p 0x5cb4a0b92730839441c834518828c2),(1,p 0x5cb4a0990730839439c834518828c2),(3,p 0x4a52)] [])
theorem t99262_ok : checkTreeNode 12 85 11 [1,6,0,3,5,10,0,4,0,9,2] [] [] t99262 = true := by
  decide +kernel
def t99261 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t99261_ok : checkTreeNode 12 85 11 [1,6,10,3,5,0,0,4,0,9,2] [] [] t99261 = true := by
  decide +kernel
def t99260 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t99260_ok : checkTreeNode 12 85 11 [1,6,0,3,5,0,0,4,0,9,2] [10] [] t99260 = true := by
  decide +kernel
def t61366 : CertTree := (.advance 9 11 t99282)
theorem t61366_ok : checkTreeNode 12 85 10 [1,6,0,3,0,0,5,4,0,8,2] [] [] t61366 = true := by
  dsimp only [t61366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99282_ok]
  decide +kernel
def t61365 : CertTree := (.branch false t99277 [(2,t99278),(4,t99279),(8,t99280),(9,t99281)])
theorem t61365_ok : checkTreeNode 12 85 10 [1,6,0,3,0,8,5,4,0,0,2] [] [] t61365 = true := by
  dsimp only [t61365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99277_ok,t99278_ok,t99279_ok,t99280_ok,t99281_ok]
  decide +kernel
def t61364 : CertTree := (.conflictDup 3 6 8 10)
theorem t61364_ok : checkTreeNode 12 85 10 [1,0,0,3,7,5,0,4,9,6,2] [] [] t61364 = true := by
  decide +kernel
def t61363 : CertTree := (.dual 48 [(2,p 0x172d281693894986962882),(1,p 0xb96940949c5922082),(2,p 0x5cb4a04922082),(3,p 0xb4a438e1882),(1,p 0xa1082)] [])
theorem t61363_ok : checkTreeNode 12 85 10 [1,0,0,3,7,5,9,4,0,6,2] [] [] t61363 = true := by
  decide +kernel
def t61362 : CertTree := (.conflictDup 2 4 4 6)
theorem t61362_ok : checkTreeNode 12 85 10 [1,0,9,3,7,5,0,4,0,6,2] [] [] t61362 = true := by
  decide +kernel
def t61361 : CertTree := (.conflictDup 0 2 3 5)
theorem t61361_ok : checkTreeNode 12 85 10 [1,9,0,3,7,5,0,4,0,6,2] [] [] t61361 = true := by
  decide +kernel
def t61360 : CertTree := (.dual 48 [(2,p 0xb96941724e61072873906962882),(1,p 0x5cb4a099073073945922082),(2,p 0x5cb4a089073073944922082),(3,p 0x5a5244739838e1882),(1,p 0x1ce70a1082)] [])
theorem t61360_ok : checkTreeNode 12 85 10 [1,0,0,3,7,5,0,4,0,6,2] [9] [] t61360 = true := by
  decide +kernel
def t61359 : CertTree := (.dual 10002 [(556,p 0x1320e61e314818a3122082),(277,p 0x1320e61e314814a3122082),(556,p 0x1120e61e314814a3122082),(278,p 0x111ce61a294814a3122082)] [])
theorem t61359_ok : checkTreeNode 12 85 10 [1,0,7,3,0,5,0,4,9,6,2] [] [] t61359 = true := by
  decide +kernel
def t61358 : CertTree := (.advance 2 4 t99276)
theorem t61358_ok : checkTreeNode 12 85 10 [1,0,7,3,0,5,9,4,0,6,2] [] [] t61358 = true := by
  dsimp only [t61358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99276_ok]
  decide +kernel
def t61357 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t61357_ok : checkTreeNode 12 85 10 [1,0,7,3,9,5,0,4,0,6,2] [] [] t61357 = true := by
  decide +kernel
def t61356 : CertTree := (.conflictDup 0 2 2 4)
theorem t61356_ok : checkTreeNode 12 85 10 [1,9,7,3,0,5,0,4,0,6,2] [] [] t61356 = true := by
  decide +kernel
def t61355 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t61355_ok : checkTreeNode 12 85 10 [1,0,7,3,0,5,0,4,0,6,2] [9] [] t61355 = true := by
  decide +kernel
def t61354 : CertTree := (.dual 20 [(3,p 0x1320e61a314824418820c2),(1,p 0x2641cc34629020c6),(4,p 0x294a)] [])
theorem t61354_ok : checkTreeNode 12 85 10 [1,7,0,3,0,5,0,4,6,9,2] [] [] t61354 = true := by
  decide +kernel
def t61353 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t61353_ok : checkTreeNode 12 85 10 [1,7,0,3,0,5,9,4,6,0,2] [] [] t61353 = true := by
  decide +kernel
def t61352 : CertTree := (.dual 10005 [(385,p 0xb96a48b520b96730939449c834618830c2),(769,p 0x2e5a922d482641cc2c418820c2),(769,p 0x5a94)] [])
theorem t61352_ok : checkTreeNode 12 85 10 [1,7,0,3,9,5,0,4,6,0,2] [] [] t61352 = true := by
  decide +kernel
def t61351 : CertTree := (.dual 10001 [(455,p 0xb96a48b520992730f18a40c51852882942),(454,p 0x2e5a922d482641cc3462902946),(909,p 0x172d4914a41320e61a3148)] [])
theorem t61351_ok : checkTreeNode 12 85 10 [1,7,9,3,0,5,0,4,6,0,2] [] [] t61351 = true := by
  decide +kernel
def t61350 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t61350_ok : checkTreeNode 12 85 10 [1,7,0,3,0,5,0,4,6,0,2] [9] [] t61350 = true := by
  decide +kernel
def t61349 : CertTree := (.advance 9 11 t99275)
theorem t61349_ok : checkTreeNode 12 85 10 [1,6,0,3,0,5,0,4,9,8,2] [] [] t61349 = true := by
  dsimp only [t61349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99275_ok]
  decide +kernel
def t61348 : CertTree := (.advance 9 11 t99274)
theorem t61348_ok : checkTreeNode 12 85 10 [1,6,0,3,0,5,9,4,0,8,2] [] [] t61348 = true := by
  dsimp only [t61348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99274_ok]
  decide +kernel
def t61347 : CertTree := (.advance 9 11 t99273)
theorem t61347_ok : checkTreeNode 12 85 10 [1,6,0,3,9,5,0,4,0,8,2] [] [] t61347 = true := by
  dsimp only [t61347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99273_ok]
  decide +kernel
def t61346 : CertTree := (.dual 10000 [(1429,p 0xb92941120e61a3148),(1428,p 0xa9294111ce61a2948)] [])
theorem t61346_ok : checkTreeNode 12 85 10 [1,6,9,3,0,5,0,4,0,8,2] [] [] t61346 = true := by
  decide +kernel
def t61345 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t61345_ok : checkTreeNode 12 85 10 [1,6,0,3,0,5,0,4,0,8,2] [9] [] t61345 = true := by
  decide +kernel
def t61344 : CertTree := (.branch false t99269 [(2,t99270),(4,t99271),(6,t99272)])
theorem t61344_ok : checkTreeNode 12 85 10 [1,6,0,3,0,5,0,4,8,9,2] [] [] t61344 = true := by
  dsimp only [t61344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99269_ok,t99270_ok,t99271_ok,t99272_ok]
  decide +kernel
def t61343 : CertTree := (.dual 7 [(1,p 0x5cb5245a9029471e39482c418820c2)] [])
theorem t61343_ok : checkTreeNode 12 85 10 [1,6,0,3,0,5,9,4,8,0,2] [] [] t61343 = true := by
  decide +kernel
def t61342 : CertTree := (.conflictDup 3 5 7 9)
theorem t61342_ok : checkTreeNode 12 85 10 [1,6,0,3,9,5,0,4,8,0,2] [] [] t61342 = true := by
  decide +kernel
def t61341 : CertTree := (.conflictDup 2 4 7 9)
theorem t61341_ok : checkTreeNode 12 85 10 [1,6,9,3,0,5,0,4,8,0,2] [] [] t61341 = true := by
  decide +kernel
def t61340 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t61340_ok : checkTreeNode 12 85 10 [1,6,0,3,0,5,0,4,8,0,2] [9] [] t61340 = true := by
  decide +kernel
def t61339 : CertTree := (.branch false t99265 [(2,t99266),(4,t99267),(8,t99268)])
theorem t61339_ok : checkTreeNode 12 85 10 [1,6,0,3,0,5,8,4,0,9,2] [] [] t61339 = true := by
  dsimp only [t61339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99265_ok,t99266_ok,t99267_ok,t99268_ok]
  decide +kernel
def t61338 : CertTree := (.conflictDup 5 7 7 9)
theorem t61338_ok : checkTreeNode 12 85 10 [1,6,0,3,0,5,8,4,9,0,2] [] [] t61338 = true := by
  decide +kernel
def t61337 : CertTree := (.conflictDup 3 5 6 8)
theorem t61337_ok : checkTreeNode 12 85 10 [1,6,0,3,9,5,8,4,0,0,2] [] [] t61337 = true := by
  decide +kernel
def t61336 : CertTree := (.conflictDup 2 4 6 8)
theorem t61336_ok : checkTreeNode 12 85 10 [1,6,9,3,0,5,8,4,0,0,2] [] [] t61336 = true := by
  decide +kernel
def t61335 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t61335_ok : checkTreeNode 12 85 10 [1,6,0,3,0,5,8,4,0,0,2] [9] [] t61335 = true := by
  decide +kernel
def t61334 : CertTree := (.branch false t99260 [(2,t99261),(5,t99262),(6,t99263),(8,t99264)])
theorem t61334_ok : checkTreeNode 12 85 10 [1,6,0,3,5,0,0,4,0,9,2] [] [] t61334 = true := by
  dsimp only [t61334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99260_ok,t99261_ok,t99262_ok,t99263_ok,t99264_ok]
  decide +kernel
def t61333 : CertTree := (.dual 42 [(1,p 0x172d4916a4174c8314418834618830c2),(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a413448314398834518828c2)] [])
theorem t61333_ok : checkTreeNode 12 85 10 [1,6,0,3,5,0,0,4,9,0,2] [] [] t61333 = true := by
  decide +kernel
def t61332 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t61332_ok : checkTreeNode 12 85 10 [1,6,0,3,5,0,9,4,0,0,2] [] [] t61332 = true := by
  decide +kernel
def t61331 : CertTree := (.dual 10001 [(667,p 0x175cb4a0b92730839439c834518828c2),(333,p 0x175cb4a0990730839439c834518828c2),(1000,p 0x2a4a52)] [])
theorem t61331_ok : checkTreeNode 12 85 10 [1,6,0,3,5,9,0,4,0,0,2] [] [] t61331 = true := by
  decide +kernel
def t61330 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873103186),(1,p 0x2eb9694134473143188),(2,p 0x2eb9694114473143188),(3,p 0x5cb4a489e318a),(1,p 0x2d4a1e318c)] [])
theorem t61330_ok : checkTreeNode 12 85 10 [1,6,9,3,5,0,0,4,0,0,2] [] [] t61330 = true := by
  decide +kernel
def t61329 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398834518828c2),(1,p 0x2eb96941344731431882c418820c2),(2,p 0x2eb969411447314318824418820c2),(3,p 0x5cb4a489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t61329_ok : checkTreeNode 12 85 10 [1,6,0,3,5,0,0,4,0,0,2] [9] [] t61329 = true := by
  decide +kernel
def t32583 : CertTree := (.dual 10002 [(833,p 0x2679a314824418820c2),(834,p 0x2279a294824418820c2),(4166,p 0x79a294a)] [])
theorem t32583_ok : checkTreeNode 12 85 9 [1,6,0,3,0,0,0,4,5,8,2] [] [] t32583 = true := by
  decide +kernel
def t32582 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t32582_ok : checkTreeNode 12 85 9 [1,6,0,3,0,0,8,4,5,0,2] [] [] t32582 = true := by
  decide +kernel
def t32581 : CertTree := (.dual 10000 [(217,p 0x172d4916a4172ce626494834518828c2),(1305,p 0x172d4916a41320e61a314824418820c2),(1739,p 0x294a)] [])
theorem t32581_ok : checkTreeNode 12 85 9 [1,6,0,3,0,8,0,4,5,0,2] [] [] t32581 = true := by
  decide +kernel
def t32580 : CertTree := (.dual 10003 [(380,p 0x172d4916a4174c9314418834518828c2),(886,p 0x172d4916a41344631431882c418820c2),(633,p 0x2d4a1e318c),(379,p 0xa528318c)] [])
theorem t32580_ok : checkTreeNode 12 85 9 [1,6,0,3,8,0,0,4,5,0,2] [] [] t32580 = true := by
  decide +kernel
def t32579 : CertTree := (.dual 48 [(2,p 0x172d4916a4174d11ca40c51852882942),(1,p 0x5cb5245a904d13c62902946),(2,p 0x2e5a922d482289e3148),(3,p 0x172d492279a2948),(1,p 0xb52879a294a)] [])
theorem t32579_ok : checkTreeNode 12 85 9 [1,6,8,3,0,0,0,4,5,0,2] [] [] t32579 = true := by
  decide +kernel
def t32578 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t32578_ok : checkTreeNode 12 85 9 [1,6,0,3,0,0,0,4,5,0,2] [8] [] t32578 = true := by
  decide +kernel
def t32577 : CertTree := (.advance 6 8 t61366)
theorem t32577_ok : checkTreeNode 12 85 9 [1,6,0,3,0,0,5,4,0,8,2] [] [] t32577 = true := by
  dsimp only [t32577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61366_ok]
  decide +kernel
def t32576 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t32576_ok : checkTreeNode 12 85 9 [1,6,0,3,0,0,5,4,8,0,2] [] [] t32576 = true := by
  decide +kernel
def t32575 : CertTree := (.advance 6 8 t61365)
theorem t32575_ok : checkTreeNode 12 85 9 [1,6,0,3,0,8,5,4,0,0,2] [] [] t32575 = true := by
  dsimp only [t32575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61365_ok]
  decide +kernel
def t32574 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t32574_ok : checkTreeNode 12 85 9 [1,6,0,3,8,0,5,4,0,0,2] [] [] t32574 = true := by
  decide +kernel
def t32573 : CertTree := (.dual 10001 [(526,p 0x175cb4a05a4e4d11ca40c51852882942),(527,p 0x5d72d281293913c62902946),(526,p 0x174c94a08962948)] [])
theorem t32573_ok : checkTreeNode 12 85 9 [1,6,8,3,0,0,5,4,0,0,2] [] [] t32573 = true := by
  decide +kernel
def t32572 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t32572_ok : checkTreeNode 12 85 9 [1,6,0,3,0,0,5,4,0,0,2] [8] [] t32572 = true := by
  decide +kernel
def t32571 : CertTree := (.branch false t61360 [(1,t61361),(2,t61362),(6,t61363),(8,t61364)])
theorem t32571_ok : checkTreeNode 12 85 9 [1,0,0,3,7,5,0,4,0,6,2] [] [] t32571 = true := by
  dsimp only [t32571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61360_ok,t61361_ok,t61362_ok,t61363_ok,t61364_ok]
  decide +kernel
def t32570 : CertTree := (.branch false t61355 [(1,t61356),(4,t61357),(6,t61358),(8,t61359)])
theorem t32570_ok : checkTreeNode 12 85 9 [1,0,7,3,0,5,0,4,0,6,2] [] [] t32570 = true := by
  dsimp only [t32570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61355_ok,t61356_ok,t61357_ok,t61358_ok,t61359_ok]
  decide +kernel
def t32569 : CertTree := (.branch false t61350 [(2,t61351),(4,t61352),(6,t61353),(9,t61354)])
theorem t32569_ok : checkTreeNode 12 85 9 [1,7,0,3,0,5,0,4,6,0,2] [] [] t32569 = true := by
  dsimp only [t32569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61350_ok,t61351_ok,t61352_ok,t61353_ok,t61354_ok]
  decide +kernel
def t32568 : CertTree := (.branch false t61345 [(2,t61346),(4,t61347),(6,t61348),(8,t61349)])
theorem t32568_ok : checkTreeNode 12 85 9 [1,6,0,3,0,5,0,4,0,8,2] [] [] t32568 = true := by
  dsimp only [t32568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61345_ok,t61346_ok,t61347_ok,t61348_ok,t61349_ok]
  decide +kernel
def t32567 : CertTree := (.branch false t61340 [(2,t61341),(4,t61342),(6,t61343),(9,t61344)])
theorem t32567_ok : checkTreeNode 12 85 9 [1,6,0,3,0,5,0,4,8,0,2] [] [] t32567 = true := by
  dsimp only [t32567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61340_ok,t61341_ok,t61342_ok,t61343_ok,t61344_ok]
  decide +kernel
def t32566 : CertTree := (.branch false t61335 [(2,t61336),(4,t61337),(8,t61338),(9,t61339)])
theorem t32566_ok : checkTreeNode 12 85 9 [1,6,0,3,0,5,8,4,0,0,2] [] [] t32566 = true := by
  dsimp only [t32566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61335_ok,t61336_ok,t61337_ok,t61338_ok,t61339_ok]
  decide +kernel
def t32565 : CertTree := (.dual 9998 [(833,p 0x175cb4a0b92730839441c834618830c2),(1667,p 0x2e4a52)] [])
theorem t32565_ok : checkTreeNode 12 85 9 [1,6,0,3,8,5,0,4,0,0,2] [] [] t32565 = true := by
  decide +kernel
def t32564 : CertTree := (.dual 10000 [(238,p 0x175cb4a0990730f18a40c51862883142),(952,p 0x2eb92941120e61a2948),(477,p 0x2ea92941120e61a2948),(952,p 0x2ea9294111ce61a2948),(238,p 0x5c94a4294a)] [])
theorem t32564_ok : checkTreeNode 12 85 9 [1,6,8,3,0,5,0,4,0,0,2] [] [] t32564 = true := by
  decide +kernel
def t32563 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t32563_ok : checkTreeNode 12 85 9 [1,6,0,3,0,5,0,4,0,0,2] [8] [] t32563 = true := by
  decide +kernel
def t32562 : CertTree := (.branch false t61329 [(2,t61330),(5,t61331),(6,t61332),(8,t61333),(9,t61334)])
theorem t32562_ok : checkTreeNode 12 85 9 [1,6,0,3,5,0,0,4,0,0,2] [] [] t32562 = true := by
  dsimp only [t32562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61329_ok,t61330_ok,t61331_ok,t61332_ok,t61333_ok,t61334_ok]
  decide +kernel
def t16336 : CertTree := (.branch false t32578 [(2,t32579),(4,t32580),(5,t32581),(6,t32582),(9,t32583)])
theorem t16336_ok : checkTreeNode 12 85 8 [1,6,0,3,0,0,0,4,5,0,2] [] [] t16336 = true := by
  dsimp only [t16336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32578_ok,t32579_ok,t32580_ok,t32581_ok,t32582_ok,t32583_ok]
  decide +kernel
def t16335 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t16335_ok : checkTreeNode 12 85 8 [1,0,0,3,0,0,5,4,7,6,2] [] [] t16335 = true := by
  decide +kernel
def t16334 : CertTree := (.dual 9998 [(333,p 0xb96940b49c5a4c44829079a3082),(500,p 0xb96940b49c5a4c4482906922082),(834,p 0x48a1082),(1000,p 0xa1082)] [])
theorem t16334_ok : checkTreeNode 12 85 8 [1,0,0,3,0,7,5,4,0,6,2] [] [] t16334 = true := by
  decide +kernel
def t16333 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t16333_ok : checkTreeNode 12 85 8 [1,0,0,3,7,0,5,4,0,6,2] [] [] t16333 = true := by
  decide +kernel
def t16332 : CertTree := (.dual 10001 [(781,p 0xb96940b49c9a2394818a3162882),(313,p 0xb96940949c89a294814a3122082),(156,p 0xd14a50a1082),(781,p 0x18c60a1082)] [])
theorem t16332_ok : checkTreeNode 12 85 8 [1,0,7,3,0,0,5,4,0,6,2] [] [] t16332 = true := by
  decide +kernel
def t16331 : CertTree := (.conflictDup 0 2 9 11)
theorem t16331_ok : checkTreeNode 12 85 8 [1,7,0,3,0,0,5,4,0,6,2] [] [] t16331 = true := by
  decide +kernel
def t16330 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t16330_ok : checkTreeNode 12 85 8 [1,0,0,3,0,0,5,4,0,6,2] [7] [] t16330 = true := by
  decide +kernel
def t16329 : CertTree := (.branch false t32572 [(2,t32573),(4,t32574),(5,t32575),(8,t32576),(9,t32577)])
theorem t16329_ok : checkTreeNode 12 85 8 [1,6,0,3,0,0,5,4,0,0,2] [] [] t16329 = true := by
  dsimp only [t16329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32572_ok,t32573_ok,t32574_ok,t32575_ok,t32576_ok,t32577_ok]
  decide +kernel
def t16328 : CertTree := (.dual 10000 [(417,p 0x2649cc3c62905922082),(416,p 0x2641cc3c62905922082),(417,p 0x2641cc3462904922082),(833,p 0x2239cc34629048a1082),(417,p 0xa1082)] [])
theorem t16328_ok : checkTreeNode 12 85 8 [1,0,0,3,0,5,0,4,7,6,2] [] [] t16328 = true := by
  decide +kernel
def t16327 : CertTree := (.dual 9998 [(833,p 0xb96940b49c5a4c4482906962882),(1667,p 0x38a1082)] [])
theorem t16327_ok : checkTreeNode 12 85 8 [1,0,0,3,0,5,7,4,0,6,2] [] [] t16327 = true := by
  decide +kernel
def t16326 : CertTree := (.advance 9 11 t32571)
theorem t16326_ok : checkTreeNode 12 85 8 [1,0,0,3,7,5,0,4,0,6,2] [] [] t16326 = true := by
  dsimp only [t16326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32571_ok]
  decide +kernel
def t16325 : CertTree := (.advance 9 11 t32570)
theorem t16325_ok : checkTreeNode 12 85 8 [1,0,7,3,0,5,0,4,0,6,2] [] [] t16325 = true := by
  dsimp only [t16325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32570_ok]
  decide +kernel
def t16324 : CertTree := (.conflictDup 0 2 9 11)
theorem t16324_ok : checkTreeNode 12 85 8 [1,7,0,3,0,5,0,4,0,6,2] [] [] t16324 = true := by
  decide +kernel
def t16323 : CertTree := (.dual 48 [(2,p 0x172d282e49cc4472906962882),(1,p 0x172d282641cc3c62905922082),(2,p 0x172d282241cc3c62904922082),(3,p 0x2d292239cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t16323_ok : checkTreeNode 12 85 8 [1,0,0,3,0,5,0,4,0,6,2] [7] [] t16323 = true := by
  decide +kernel
def t16322 : CertTree := (.dual 10000 [(417,p 0x2649cc3c62905922082),(416,p 0x2641cc3c62905922082),(417,p 0x2641cc3462904922082),(833,p 0x2239cc34629048a1082),(417,p 0xa1082)] [])
theorem t16322_ok : checkTreeNode 12 85 8 [1,0,0,3,0,5,0,4,6,7,2] [] [] t16322 = true := by
  decide +kernel
def t16321 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t16321_ok : checkTreeNode 12 85 8 [1,0,0,3,0,5,7,4,6,0,2] [] [] t16321 = true := by
  decide +kernel
def t16320 : CertTree := (.conflictDup 3 5 7 9)
theorem t16320_ok : checkTreeNode 12 85 8 [1,0,0,3,7,5,0,4,6,0,2] [] [] t16320 = true := by
  decide +kernel
def t16319 : CertTree := (.conflictDup 2 4 7 9)
theorem t16319_ok : checkTreeNode 12 85 8 [1,0,7,3,0,5,0,4,6,0,2] [] [] t16319 = true := by
  decide +kernel
def t16318 : CertTree := (.advance 0 2 t32569)
theorem t16318_ok : checkTreeNode 12 85 8 [1,7,0,3,0,5,0,4,6,0,2] [] [] t16318 = true := by
  dsimp only [t16318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32569_ok]
  decide +kernel
def t16317 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc4472906962882),(1,p 0x2e5a922d482641cc3c62905922082),(2,p 0x2e5a922d482241cc3c62904922082),(3,p 0x172d492239cc34529038e1882),(1,p 0xb52839ce14a50a1082)] [])
theorem t16317_ok : checkTreeNode 12 85 8 [1,0,0,3,0,5,0,4,6,0,2] [7] [] t16317 = true := by
  decide +kernel
def t16316 : CertTree := (.branch false t32563 [(2,t32564),(4,t32565),(6,t32566),(8,t32567),(9,t32568)])
theorem t16316_ok : checkTreeNode 12 85 8 [1,6,0,3,0,5,0,4,0,0,2] [] [] t16316 = true := by
  dsimp only [t16316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32563_ok,t32564_ok,t32565_ok,t32566_ok,t32567_ok,t32568_ok]
  decide +kernel
def t16315 : CertTree := (.advance 3 5 t32562)
theorem t16315_ok : checkTreeNode 12 85 8 [1,6,0,3,5,0,0,4,0,0,2] [] [] t16315 = true := by
  dsimp only [t16315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32562_ok]
  decide +kernel
def t7568 : CertTree := (.dual 10001 [(234,p 0x5d73c72906922082),(351,p 0x54f3c62905922082),(351,p 0x4cf3c629058e1882),(204,p 0x4cf3c629048e1882),(410,p 0x3cf34529048e1882),(146,p 0x3cf34529048a1082),(29,p 0x3cf34529038a1082),(1140,p 0xf34529438a1082)] [])
theorem t7568_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,0,4,5,6,2] [] [] t7568 = true := by
  decide +kernel
def t7567 : CertTree := (.dual 10001 [(625,p 0x2e5a922d4816a3934472906962882),(156,p 0x2e5a922d4816a3913c62904922082),(313,p 0x172d4916a4113c62904922082),(156,p 0x172d4916a4112c52904922082),(469,p 0x16a50d14a50a1082)] [])
theorem t7567_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,6,4,5,0,2] [] [] t7567 = true := by
  decide +kernel
def t7566 : CertTree := (.dual 10003 [(1429,p 0x2e5a922d482649cc3c62905922082),(714,p 0x16a50b14a40a1082)] [])
theorem t7566_ok : checkTreeNode 12 85 7 [1,0,0,3,0,6,0,4,5,0,2] [] [] t7566 = true := by
  decide +kernel
def t7565 : CertTree := (.conflictDup 3 5 7 9)
theorem t7565_ok : checkTreeNode 12 85 7 [1,0,0,3,6,0,0,4,5,0,2] [] [] t7565 = true := by
  decide +kernel
def t7564 : CertTree := (.conflictDup 2 4 7 9)
theorem t7564_ok : checkTreeNode 12 85 7 [1,0,6,3,0,0,0,4,5,0,2] [] [] t7564 = true := by
  decide +kernel
def t7563 : CertTree := (.advance 0 2 t16336)
theorem t7563_ok : checkTreeNode 12 85 7 [1,6,0,3,0,0,0,4,5,0,2] [] [] t7563 = true := by
  dsimp only [t7563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16336_ok]
  decide +kernel
def t7562 : CertTree := (.dual 48 [(2,p 0x5cb5245a905d34472906962882),(1,p 0x5cb5245a904d13c62905922082),(2,p 0x5cb5245a904513c62904922082),(3,p 0x2e5a9244f34529038e1882),(1,p 0x5a943cd14a50a1082)] [])
theorem t7562_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,0,4,5,0,2] [6] [] t7562 = true := by
  decide +kernel
def t7561 : CertTree := (.branch false t16330 [(1,t16331),(2,t16332),(4,t16333),(5,t16334),(8,t16335)])
theorem t7561_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,5,4,0,6,2] [] [] t7561 = true := by
  dsimp only [t7561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16330_ok,t16331_ok,t16332_ok,t16333_ok,t16334_ok,t16335_ok]
  decide +kernel
def t7560 : CertTree := (.dual 10001 [(625,p 0x2e5a922d4816a3934472906962882),(156,p 0x2e5a922d4816a3913c62904922082),(313,p 0x172d4916a4113c62904922082),(156,p 0x172d4916a4112c52904922082),(469,p 0x16a50d14a50a1082)] [])
theorem t7560_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,5,4,6,0,2] [] [] t7560 = true := by
  decide +kernel
def t7559 : CertTree := (.dual 9998 [(833,p 0x2eb96940b49c5a4c4482906962882),(834,p 0xb52848a1082)] [])
theorem t7559_ok : checkTreeNode 12 85 7 [1,0,0,3,0,6,5,4,0,0,2] [] [] t7559 = true := by
  decide +kernel
def t7558 : CertTree := (.conflictDup 3 5 6 8)
theorem t7558_ok : checkTreeNode 12 85 7 [1,0,0,3,6,0,5,4,0,0,2] [] [] t7558 = true := by
  decide +kernel
def t7557 : CertTree := (.conflictDup 2 4 6 8)
theorem t7557_ok : checkTreeNode 12 85 7 [1,0,6,3,0,0,5,4,0,0,2] [] [] t7557 = true := by
  decide +kernel
def t7556 : CertTree := (.advance 0 2 t16329)
theorem t7556_ok : checkTreeNode 12 85 7 [1,6,0,3,0,0,5,4,0,0,2] [] [] t7556 = true := by
  dsimp only [t7556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16329_ok]
  decide +kernel
def t7555 : CertTree := (.dual 48 [(2,p 0x5d72d281693934472906962882),(1,p 0x5d72d281293913c62905922082),(2,p 0x2eb9694113c62904922082),(3,p 0xb96948f34529038e1882),(1,p 0x16a50d14a50a1082)] [])
theorem t7555_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,5,4,0,0,2] [6] [] t7555 = true := by
  decide +kernel
def t7554 : CertTree := (.branch false t16323 [(1,t16324),(2,t16325),(4,t16326),(6,t16327),(8,t16328)])
theorem t7554_ok : checkTreeNode 12 85 7 [1,0,0,3,0,5,0,4,0,6,2] [] [] t7554 = true := by
  dsimp only [t7554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16323_ok,t16324_ok,t16325_ok,t16326_ok,t16327_ok,t16328_ok]
  decide +kernel
def t7553 : CertTree := (.branch false t16317 [(1,t16318),(2,t16319),(4,t16320),(6,t16321),(9,t16322)])
theorem t7553_ok : checkTreeNode 12 85 7 [1,0,0,3,0,5,0,4,6,0,2] [] [] t7553 = true := by
  dsimp only [t7553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16317_ok,t16318_ok,t16319_ok,t16320_ok,t16321_ok,t16322_ok]
  decide +kernel
def t7552 : CertTree := (.dual 9998 [(833,p 0x2eb96940b49c5a4c4482906962882),(834,p 0xb52848a1082)] [])
theorem t7552_ok : checkTreeNode 12 85 7 [1,0,0,3,0,5,6,4,0,0,2] [] [] t7552 = true := by
  decide +kernel
def t7551 : CertTree := (.dual 10000 [(278,p 0x2eb96941324e610728839069a3082),(555,p 0x2eb96941324e61072873906922082),(278,p 0x2eb96941320e61072873906922082),(93,p 0x5d725280a1082),(1018,p 0x1725290a1082)] [])
theorem t7551_ok : checkTreeNode 12 85 7 [1,0,0,3,6,5,0,4,0,0,2] [] [] t7551 = true := by
  decide +kernel
def t7550 : CertTree := (.dual 10002 [(306,p 0x2eb9694172ce622414820a31a3082),(612,p 0x2eb96941320e61a314814a3122082),(409,p 0x2eb94941120e61a314814a3122082),(408,p 0x5a941ce70a1082)] [])
theorem t7550_ok : checkTreeNode 12 85 7 [1,0,6,3,0,5,0,4,0,0,2] [] [] t7550 = true := by
  decide +kernel
def t7549 : CertTree := (.advance 0 2 t16316)
theorem t7549_ok : checkTreeNode 12 85 7 [1,6,0,3,0,5,0,4,0,0,2] [] [] t7549 = true := by
  dsimp only [t7549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16316_ok]
  decide +kernel
def t7548 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc4472906962882),(1,p 0x5d72d282641cc3c62905922082),(2,p 0x5d72d282241cc3c62904922082),(3,p 0x172d292239cc34529038e1882),(1,p 0xb52839ce14a50a1082)] [])
theorem t7548_ok : checkTreeNode 12 85 7 [1,0,0,3,0,5,0,4,0,0,2] [6] [] t7548 = true := by
  decide +kernel
def t7547 : CertTree := (.conflictDup 3 5 9 11)
theorem t7547_ok : checkTreeNode 12 85 7 [1,0,0,3,5,0,0,4,0,6,2] [] [] t7547 = true := by
  decide +kernel
def t7546 : CertTree := (.dual 50 [(4,p 0x2e5a922d482e99062873106962882),(1,p 0x2e5a922d482678c62863105962882),(1,p 0xb96a48f34631438a1082),(1,p 0x16a50f18c60a1082),(3,p 0x5a9418c60a1082)] [])
theorem t7546_ok : checkTreeNode 12 85 7 [1,0,0,3,5,0,0,4,6,0,2] [] [] t7546 = true := by
  decide +kernel
def t7545 : CertTree := (.dual 10 [(1,p 0x2eb96940b49c99062873106962882)] [])
theorem t7545_ok : checkTreeNode 12 85 7 [1,0,0,3,5,0,6,4,0,0,2] [] [] t7545 = true := by
  decide +kernel
def t7544 : CertTree := (.dual 10000 [(278,p 0x2eb96941324e610728839069a3082),(555,p 0x2eb96941324e61072873906922082),(278,p 0x2eb96941320e61072873906922082),(93,p 0x5d725280a1082),(1018,p 0x1725290a1082)] [])
theorem t7544_ok : checkTreeNode 12 85 7 [1,0,0,3,5,6,0,4,0,0,2] [] [] t7544 = true := by
  decide +kernel
def t7543 : CertTree := (.dual 10002 [(531,p 0x2eb9694174c8314398818c3162882),(439,p 0x2eb969413447314398818c3162882),(151,p 0x175ca4a079a318a18c40a1082),(19,p 0x175c94a079a318a18c40a1082),(15,p 0x175494a079a318a18c40a1082),(19,p 0x5ca4a479a318a18c40a1082),(351,p 0xb94948f18c60a1082),(215,p 0x16a50f18c60a1082),(317,p 0x5a941ce70a1082),(34,p 0x2d4a0a1082)] [])
theorem t7543_ok : checkTreeNode 12 85 7 [1,0,6,3,5,0,0,4,0,0,2] [] [] t7543 = true := by
  decide +kernel
def t7542 : CertTree := (.advance 0 2 t16315)
theorem t7542_ok : checkTreeNode 12 85 7 [1,6,0,3,5,0,0,4,0,0,2] [] [] t7542 = true := by
  dsimp only [t7542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16315_ok]
  decide +kernel
def t7541 : CertTree := (.dual 48 [(2,p 0x5d72d282e99062873106962882),(1,p 0x5d72d282688e62863105922082),(2,p 0x5d72d282288e62863104922082),(3,p 0xb9694913c631438e1882),(1,p 0x16a50f18c60a1082)] [])
theorem t7541_ok : checkTreeNode 12 85 7 [1,0,0,3,5,0,0,4,0,0,2] [6] [] t7541 = true := by
  decide +kernel
def t2935 : CertTree := (.branch false t7562 [(1,t7563),(2,t7564),(4,t7565),(5,t7566),(6,t7567),(9,t7568)])
theorem t2935_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,0,4,5,0,2] [] [] t2935 = true := by
  dsimp only [t2935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7562_ok,t7563_ok,t7564_ok,t7565_ok,t7566_ok,t7567_ok,t7568_ok]
  decide +kernel
def t2934 : CertTree := (.branch false t7555 [(1,t7556),(2,t7557),(4,t7558),(5,t7559),(8,t7560),(9,t7561)])
theorem t2934_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,5,4,0,0,2] [] [] t2934 = true := by
  dsimp only [t2934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7555_ok,t7556_ok,t7557_ok,t7558_ok,t7559_ok,t7560_ok,t7561_ok]
  decide +kernel
def t2933 : CertTree := (.branch false t7548 [(1,t7549),(2,t7550),(4,t7551),(6,t7552),(8,t7553),(9,t7554)])
theorem t2933_ok : checkTreeNode 12 85 6 [1,0,0,3,0,5,0,4,0,0,2] [] [] t2933 = true := by
  dsimp only [t2933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7548_ok,t7549_ok,t7550_ok,t7551_ok,t7552_ok,t7553_ok,t7554_ok]
  decide +kernel
def t2932 : CertTree := (.branch false t7541 [(1,t7542),(2,t7543),(5,t7544),(6,t7545),(8,t7546),(9,t7547)])
theorem t2932_ok : checkTreeNode 12 85 6 [1,0,0,3,5,0,0,4,0,0,2] [] [] t2932 = true := by
  dsimp only [t2932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7541_ok,t7542_ok,t7543_ok,t7544_ok,t7545_ok,t7546_ok,t7547_ok]
  decide +kernel
end Pure12L85
