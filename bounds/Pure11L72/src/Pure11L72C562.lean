import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t199803 : CertTree := (.conflictDup 0 3 6 8)
theorem t199803_ok : checkTreeNode 11 72 13 [3,1,10,8,0,5,2,12,9,6] [] [] t199803 = true := by
  decide +kernel
def t199802 : CertTree := (.conflictDup 1 4 4 7)
theorem t199802_ok : checkTreeNode 11 72 13 [3,1,10,8,12,5,2,0,9,6] [] [] t199802 = true := by
  decide +kernel
def t199801 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t199801_ok : checkTreeNode 11 72 13 [3,1,10,8,0,5,2,0,9,6] [12] [] t199801 = true := by
  decide +kernel
def t172603 : CertTree := (.conflictDup 3 5 7 9)
theorem t172603_ok : checkTreeNode 11 72 12 [3,1,0,9,10,5,2,11,8,6] [] [] t172603 = true := by
  decide +kernel
def t172602 : CertTree := (.conflictDup 0 3 4 6)
theorem t172602_ok : checkTreeNode 11 72 12 [3,1,11,9,10,5,2,0,8,6] [] [] t172602 = true := by
  decide +kernel
def t172601 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t172601_ok : checkTreeNode 11 72 12 [3,1,0,9,10,5,2,0,8,6] [11] [] t172601 = true := by
  decide +kernel
def t172600 : CertTree := (.branch false t199801 [(4,t199802),(7,t199803)])
theorem t172600_ok : checkTreeNode 11 72 12 [3,1,10,8,0,5,2,0,9,6] [] [] t172600 = true := by
  dsimp only [t172600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199801_ok,t199802_ok,t199803_ok]
  decide +kernel
def t137529 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t137529_ok : checkTreeNode 11 72 11 [3,1,0,9,0,5,2,10,8,6] [] [] t137529 = true := by
  decide +kernel
def t137528 : CertTree := (.branch false t172601 [(2,t172602),(7,t172603)])
theorem t137528_ok : checkTreeNode 11 72 11 [3,1,0,9,10,5,2,0,8,6] [] [] t137528 = true := by
  dsimp only [t137528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172601_ok,t172602_ok,t172603_ok]
  decide +kernel
def t137527 : CertTree := (.conflictDup 0 3 8 10)
theorem t137527_ok : checkTreeNode 11 72 11 [3,1,10,9,0,5,2,0,8,6] [] [] t137527 = true := by
  decide +kernel
def t137526 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t137526_ok : checkTreeNode 11 72 11 [3,1,0,9,0,5,2,0,8,6] [10] [] t137526 = true := by
  decide +kernel
def t137525 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t137525_ok : checkTreeNode 11 72 11 [3,1,0,8,0,5,2,10,9,6] [] [] t137525 = true := by
  decide +kernel
def t137524 : CertTree := (.conflictDup 4 6 8 10)
theorem t137524_ok : checkTreeNode 11 72 11 [3,1,0,8,10,5,2,0,9,6] [] [] t137524 = true := by
  decide +kernel
def t137523 : CertTree := (.advance 1 3 t172600)
theorem t137523_ok : checkTreeNode 11 72 11 [3,1,10,8,0,5,2,0,9,6] [] [] t137523 = true := by
  dsimp only [t137523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172600_ok]
  decide +kernel
def t137522 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t137522_ok : checkTreeNode 11 72 11 [3,1,0,8,0,5,2,0,9,6] [10] [] t137522 = true := by
  decide +kernel
def t98692 : CertTree := (.dual 11 [(1,p 0x44d24418820c2),(1,p 0x3cd24418818c2)] [])
theorem t98692_ok : checkTreeNode 11 72 10 [3,1,0,0,0,5,2,9,8,6] [] [] t98692 = true := by
  decide +kernel
def t98691 : CertTree := (.conflictDup 4 6 8 10)
theorem t98691_ok : checkTreeNode 11 72 10 [3,1,0,0,9,5,2,0,8,6] [] [] t98691 = true := by
  decide +kernel
def t98690 : CertTree := (.branch false t137526 [(2,t137527),(4,t137528),(7,t137529)])
theorem t98690_ok : checkTreeNode 11 72 10 [3,1,0,9,0,5,2,0,8,6] [] [] t98690 = true := by
  dsimp only [t98690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137526_ok,t137527_ok,t137528_ok,t137529_ok]
  decide +kernel
def t98689 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t98689_ok : checkTreeNode 11 72 10 [3,1,9,0,0,5,2,0,8,6] [] [] t98689 = true := by
  decide +kernel
def t98688 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t98688_ok : checkTreeNode 11 72 10 [3,1,0,0,0,5,2,0,8,6] [9] [] t98688 = true := by
  decide +kernel
def t98687 : CertTree := (.conflictDup 4 7 8 10)
theorem t98687_ok : checkTreeNode 11 72 10 [3,1,0,0,8,5,2,0,9,6] [] [] t98687 = true := by
  decide +kernel
def t98686 : CertTree := (.dual 10006 [(556,p 0x54a4a0524e292614929134618830c2),(1111,p 0xa92940b1c318818c2)] [])
theorem t98686_ok : checkTreeNode 11 72 10 [3,1,0,0,8,5,2,9,0,6] [] [] t98686 = true := by
  decide +kernel
def t98685 : CertTree := (.dual 9997 [(714,p 0x555290714830a41442083c718830c2),(715,p 0x264210)] [])
theorem t98685_ok : checkTreeNode 11 72 10 [3,1,0,9,8,5,2,0,0,6] [] [] t98685 = true := by
  decide +kernel
def t98684 : CertTree := (.conflictDup 0 3 4 6)
theorem t98684_ok : checkTreeNode 11 72 10 [3,1,9,0,8,5,2,0,0,6] [] [] t98684 = true := by
  decide +kernel
def t98683 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t98683_ok : checkTreeNode 11 72 10 [3,1,0,0,8,5,2,0,0,6] [9] [] t98683 = true := by
  decide +kernel
def t98682 : CertTree := (.branch false t137522 [(2,t137523),(4,t137524),(7,t137525)])
theorem t98682_ok : checkTreeNode 11 72 10 [3,1,0,8,0,5,2,0,9,6] [] [] t98682 = true := by
  dsimp only [t98682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137522_ok,t137523_ok,t137524_ok,t137525_ok]
  decide +kernel
def t98681 : CertTree := (.dual 10001 [(116,p 0x54a4a0524e29262a41483c718830c2),(465,p 0x54a4a0524e252622394824418820c2),(931,p 0x54a4a04a4e25261e314824418820c2)] [])
theorem t98681_ok : checkTreeNode 11 72 10 [3,1,0,8,0,5,2,9,0,6] [] [] t98681 = true := by
  decide +kernel
def t98680 : CertTree := (.dual 9997 [(714,p 0x555290714830a41442083c718830c2),(715,p 0x264210)] [])
theorem t98680_ok : checkTreeNode 11 72 10 [3,1,0,8,9,5,2,0,0,6] [] [] t98680 = true := by
  decide +kernel
def t98679 : CertTree := (.dual 5 [(1,p 0xaa6420e21061e3148),(1,p 0x264210),(1,p 0x4a52)] [])
theorem t98679_ok : checkTreeNode 11 72 10 [3,1,9,8,0,5,2,0,0,6] [] [] t98679 = true := by
  decide +kernel
def t98678 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t98678_ok : checkTreeNode 11 72 10 [3,1,0,8,0,5,2,0,0,6] [9] [] t98678 = true := by
  decide +kernel
def t98677 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t98677_ok : checkTreeNode 11 72 10 [3,1,0,0,0,5,2,9,6,8] [] [] t98677 = true := by
  decide +kernel
def t98676 : CertTree := (.conflictDup 4 6 8 10)
theorem t98676_ok : checkTreeNode 11 72 10 [3,1,0,0,9,5,2,0,6,8] [] [] t98676 = true := by
  decide +kernel
def t98675 : CertTree := (.dual 10002 [(196,p 0x2a520e29062641483c718838c2),(588,p 0x2a520e25061e394824418820c2),(589,p 0x264a0e21061e314824418820c2)] [])
theorem t98675_ok : checkTreeNode 11 72 10 [3,1,0,9,0,5,2,0,6,8] [] [] t98675 = true := by
  decide +kernel
def t98674 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t98674_ok : checkTreeNode 11 72 10 [3,1,9,0,0,5,2,0,6,8] [] [] t98674 = true := by
  decide +kernel
def t98673 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t98673_ok : checkTreeNode 11 72 10 [3,1,0,0,0,5,2,0,6,8] [9] [] t98673 = true := by
  decide +kernel
def t60692 : CertTree := (.branch false t98688 [(2,t98689),(3,t98690),(4,t98691),(7,t98692)])
theorem t60692_ok : checkTreeNode 11 72 9 [3,1,0,0,0,5,2,0,8,6] [] [] t60692 = true := by
  dsimp only [t60692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98688_ok,t98689_ok,t98690_ok,t98691_ok,t98692_ok]
  decide +kernel
def t60691 : CertTree := (.dual 9999 [(1111,p 0xa94940949c4a4c44f24418820c2),(370,p 0xa94940949c4a4c3cb24418820c2),(371,p 0x2a4a503491c318818c2)] [])
theorem t60691_ok : checkTreeNode 11 72 9 [3,1,0,0,0,5,2,8,0,6] [] [] t60691 = true := by
  decide +kernel
def t60690 : CertTree := (.branch false t98683 [(2,t98684),(3,t98685),(7,t98686),(8,t98687)])
theorem t60690_ok : checkTreeNode 11 72 9 [3,1,0,0,8,5,2,0,0,6] [] [] t60690 = true := by
  dsimp only [t60690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98683_ok,t98684_ok,t98685_ok,t98686_ok,t98687_ok]
  decide +kernel
def t60689 : CertTree := (.branch false t98678 [(2,t98679),(4,t98680),(7,t98681),(8,t98682)])
theorem t60689_ok : checkTreeNode 11 72 9 [3,1,0,8,0,5,2,0,0,6] [] [] t60689 = true := by
  dsimp only [t60689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98678_ok,t98679_ok,t98680_ok,t98681_ok,t98682_ok]
  decide +kernel
def t60688 : CertTree := (.dual 10001 [(1429,p 0x551210710830f2c420c2104),(2857,p 0x5512107162108),(1428,p 0x2529162108)] [])
theorem t60688_ok : checkTreeNode 11 72 9 [3,1,8,0,0,5,2,0,0,6] [] [] t60688 = true := by
  decide +kernel
def t60687 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f34518828c2),(2,p 0x1554a41c420c3cd2c418820c2),(2,p 0x2a521034b1c318818c2),(1,p 0x2929162108)] [])
theorem t60687_ok : checkTreeNode 11 72 9 [3,1,0,0,0,5,2,0,0,6] [8] [] t60687 = true := by
  decide +kernel
def t60686 : CertTree := (.branch false t98673 [(2,t98674),(3,t98675),(4,t98676),(7,t98677)])
theorem t60686_ok : checkTreeNode 11 72 9 [3,1,0,0,0,5,2,0,6,8] [] [] t60686 = true := by
  dsimp only [t60686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98673_ok,t98674_ok,t98675_ok,t98676_ok,t98677_ok]
  decide +kernel
def t60685 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f34518828c2),(2,p 0xa94a48a520528e3cd2c418820c2),(2,p 0x54a524529034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t60685_ok : checkTreeNode 11 72 9 [3,1,0,0,0,5,2,8,6,0] [] [] t60685 = true := by
  decide +kernel
def t60684 : CertTree := (.dual 10001 [(889,p 0x1529492a520e290610828f34518828c2),(222,p 0xa94a49325071083091c318818c2)] [])
theorem t60684_ok : checkTreeNode 11 72 9 [3,1,0,0,8,5,2,0,6,0] [] [] t60684 = true := by
  decide +kernel
def t60683 : CertTree := (.dual 9999 [(667,p 0x1529492a520e25061e39482c518820c2),(666,p 0x1529492a520e21061e39482c418820c2),(4667,p 0x5294)] [])
theorem t60683_ok : checkTreeNode 11 72 9 [3,1,0,8,0,5,2,0,6,0] [] [] t60683 = true := by
  decide +kernel
def t60682 : CertTree := (.dual 10005 [(556,p 0x1529492a520e29062278e41862082102),(1111,p 0xa94a493210710830f24420c2104),(4444,p 0x5294)] [])
theorem t60682_ok : checkTreeNode 11 72 9 [3,1,8,0,0,5,2,0,6,0] [] [] t60682 = true := by
  decide +kernel
def t60681 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f34518828c2),(2,p 0x2a529254a41c420c3cd2c418820c2),(2,p 0x54a524521034b1c318818c2),(1,p 0x152949162108),(9,p 0x5294)] [])
theorem t60681_ok : checkTreeNode 11 72 9 [3,1,0,0,0,5,2,0,6,0] [8] [] t60681 = true := by
  decide +kernel
def t30967 : CertTree := (.branch false t60687 [(2,t60688),(3,t60689),(4,t60690),(7,t60691),(8,t60692)])
theorem t30967_ok : checkTreeNode 11 72 8 [3,1,0,0,0,5,2,0,0,6] [] [] t30967 = true := by
  dsimp only [t30967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60687_ok,t60688_ok,t60689_ok,t60690_ok,t60691_ok,t60692_ok]
  decide +kernel
def t30966 : CertTree := (.branch false t60681 [(2,t60682),(3,t60683),(4,t60684),(7,t60685),(9,t60686)])
theorem t30966_ok : checkTreeNode 11 72 8 [3,1,0,0,0,5,2,0,6,0] [] [] t30966 = true := by
  dsimp only [t30966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60681_ok,t60682_ok,t60683_ok,t60684_ok,t60685_ok,t60686_ok]
  decide +kernel
def t12926 : CertTree := (.advance 5 7 t30967)
theorem t12926_ok : checkTreeNode 11 72 7 [3,1,0,0,0,5,2,0,0,6] [] [] t12926 = true := by
  dsimp only [t12926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30967_ok]
  decide +kernel
def t12925 : CertTree := (.advance 5 7 t30966)
theorem t12925_ok : checkTreeNode 11 72 7 [3,1,0,0,0,5,2,0,6,0] [] [] t12925 = true := by
  dsimp only [t12925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30966_ok]
  decide +kernel
def t12924 : CertTree := (.dual 30 [(1,p 0x2aa94940a49c524c44f34518828c2),(2,p 0x1554a4a0524e3cd2c418820c2),(2,p 0xaaa525034b1c318818c2),(1,p 0x152929162108),(9,p 0x5294)] [])
theorem t12924_ok : checkTreeNode 11 72 7 [3,1,0,0,0,5,2,6,0,0] [] [] t12924 = true := by
  decide +kernel
def t12923 : CertTree := (.dual 9999 [(154,p 0x2aaaa520e29061482913c718838c2),(615,p 0x2aaaa520e250612828f2c518820c2),(923,p 0xaaa890838b1c318818c2),(1693,p 0x2a4a52)] [])
theorem t12923_ok : checkTreeNode 11 72 7 [3,1,0,0,6,5,2,0,0,0] [] [] t12923 = true := by
  decide +kernel
def t12922 : CertTree := (.dual 10003 [(455,p 0x2aaaa520e25061e39482c518820c2),(454,p 0x2aaaa4a0e25061e39482c518820c2),(455,p 0x2aaaa4a0e25061e394824418820c2),(1363,p 0x2a4a52)] [])
theorem t12922_ok : checkTreeNode 11 72 7 [3,1,0,6,0,5,2,0,0,0] [] [] t12922 = true := by
  decide +kernel
def t12921 : CertTree := (.conflictDup 1 3 5 7)
theorem t12921_ok : checkTreeNode 11 72 7 [3,1,6,0,0,5,2,0,0,0] [] [] t12921 = true := by
  decide +kernel
def t12920 : CertTree := (.dual 30 [(1,p 0x55554a41c520c44f34518828c2),(2,p 0x55554a41c420c3cd2c418820c2),(2,p 0xaaa521034b1c318818c2),(1,p 0x152929162108),(9,p 0x5294)] [])
theorem t12920_ok : checkTreeNode 11 72 7 [3,1,0,0,0,5,2,0,0,0] [6] [] t12920 = true := by
  decide +kernel
def t4119 : CertTree := (.dual 10002 [(714,p 0x555292814939344f2c518820c2),(715,p 0x55529281493913cb24418820c2),(714,p 0x5494a4294a)] [])
theorem t4119_ok : checkTreeNode 11 72 6 [3,1,0,0,0,0,2,5,0,0] [] [] t4119 = true := by
  decide +kernel
def t4118 : CertTree := (.branch false t12920 [(2,t12921),(3,t12922),(4,t12923),(7,t12924),(8,t12925),(9,t12926)])
theorem t4118_ok : checkTreeNode 11 72 6 [3,1,0,0,0,5,2,0,0,0] [] [] t4118 = true := by
  dsimp only [t4118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12920_ok,t12921_ok,t12922_ok,t12923_ok,t12924_ok,t12925_ok,t12926_ok]
  decide +kernel
end Pure11L72
