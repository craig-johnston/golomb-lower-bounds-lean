import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t107850 : CertTree := (.conflictDup 3 5 8 10)
theorem t107850_ok : checkTreeNode 12 85 11 [2,1,0,9,8,6,0,4,10,7,5] [] [] t107850 = true := by
  decide +kernel
def t107849 : CertTree := (.conflictDup 4 6 6 8)
theorem t107849_ok : checkTreeNode 12 85 11 [2,1,0,9,8,6,10,4,0,7,5] [] [] t107849 = true := by
  decide +kernel
def t107848 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t107848_ok : checkTreeNode 12 85 11 [2,1,10,9,8,6,0,4,0,7,5] [] [] t107848 = true := by
  decide +kernel
def t107847 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t107847_ok : checkTreeNode 12 85 11 [2,1,0,9,8,6,0,4,0,7,5] [10] [] t107847 = true := by
  decide +kernel
def t107846 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t107846_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,9,4,10,7,5] [] [] t107846 = true := by
  decide +kernel
def t107845 : CertTree := (.dual 9996 [(694,p 0x172d2816938b4984a4a34618830c2),(139,p 0x5cb4a04a4e34618830c2)] [])
theorem t107845_ok : checkTreeNode 12 85 11 [2,1,0,8,10,6,9,4,0,7,5] [] [] t107845 = true := by
  decide +kernel
def t107844 : CertTree := (.conflictDup 0 3 6 8)
theorem t107844_ok : checkTreeNode 12 85 11 [2,1,10,8,0,6,9,4,0,7,5] [] [] t107844 = true := by
  decide +kernel
def t107843 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t107843_ok : checkTreeNode 12 85 11 [2,1,0,8,0,6,9,4,0,7,5] [10] [] t107843 = true := by
  decide +kernel
def t107842 : CertTree := (.conflictDup 3 5 8 10)
theorem t107842_ok : checkTreeNode 12 85 11 [2,1,0,8,9,6,0,4,10,7,5] [] [] t107842 = true := by
  decide +kernel
def t107841 : CertTree := (.dual 9996 [(694,p 0x172d2816938b4984a4a34618830c2),(139,p 0x5cb4a04a4e34618830c2)] [])
theorem t107841_ok : checkTreeNode 12 85 11 [2,1,0,8,9,6,10,4,0,7,5] [] [] t107841 = true := by
  decide +kernel
def t107840 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t107840_ok : checkTreeNode 12 85 11 [2,1,10,8,9,6,0,4,0,7,5] [] [] t107840 = true := by
  decide +kernel
def t107839 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t107839_ok : checkTreeNode 12 85 11 [2,1,0,8,9,6,0,4,0,7,5] [10] [] t107839 = true := by
  decide +kernel
def t107838 : CertTree := (.conflictDup 4 6 6 8)
theorem t107838_ok : checkTreeNode 12 85 11 [2,1,0,0,6,8,10,4,9,7,5] [] [] t107838 = true := by
  decide +kernel
def t107837 : CertTree := (.conflictDup 3 5 8 10)
theorem t107837_ok : checkTreeNode 12 85 11 [2,1,0,10,6,8,0,4,9,7,5] [] [] t107837 = true := by
  decide +kernel
def t107836 : CertTree := (.conflictDup 0 3 7 9)
theorem t107836_ok : checkTreeNode 12 85 11 [2,1,10,0,6,8,0,4,9,7,5] [] [] t107836 = true := by
  decide +kernel
def t107835 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t107835_ok : checkTreeNode 12 85 11 [2,1,0,0,6,8,0,4,9,7,5] [10] [] t107835 = true := by
  decide +kernel
def t107834 : CertTree := (.conflictDup 5 7 8 10)
theorem t107834_ok : checkTreeNode 12 85 11 [2,1,0,0,6,8,9,4,10,7,5] [] [] t107834 = true := by
  decide +kernel
def t107833 : CertTree := (.dual 9996 [(694,p 0x172d2816938b4984a4a34618830c2),(139,p 0x5cb4a04a4e34618830c2)] [])
theorem t107833_ok : checkTreeNode 12 85 11 [2,1,0,10,6,8,9,4,0,7,5] [] [] t107833 = true := by
  decide +kernel
def t107832 : CertTree := (.conflictDup 0 3 6 8)
theorem t107832_ok : checkTreeNode 12 85 11 [2,1,10,0,6,8,9,4,0,7,5] [] [] t107832 = true := by
  decide +kernel
def t107831 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t107831_ok : checkTreeNode 12 85 11 [2,1,0,0,6,8,9,4,0,7,5] [10] [] t107831 = true := by
  decide +kernel
def t107830 : CertTree := (.conflictDup 4 6 7 9)
theorem t107830_ok : checkTreeNode 12 85 11 [2,1,0,9,6,8,0,4,10,7,5] [] [] t107830 = true := by
  decide +kernel
def t107829 : CertTree := (.conflictDup 4 6 6 8)
theorem t107829_ok : checkTreeNode 12 85 11 [2,1,0,9,6,8,10,4,0,7,5] [] [] t107829 = true := by
  decide +kernel
def t107828 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t107828_ok : checkTreeNode 12 85 11 [2,1,10,9,6,8,0,4,0,7,5] [] [] t107828 = true := by
  decide +kernel
def t107827 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t107827_ok : checkTreeNode 12 85 11 [2,1,0,9,6,8,0,4,0,7,5] [10] [] t107827 = true := by
  decide +kernel
def t107826 : CertTree := (.conflictDup 4 6 8 10)
theorem t107826_ok : checkTreeNode 12 85 11 [2,1,0,6,9,8,0,4,10,7,5] [] [] t107826 = true := by
  decide +kernel
def t107825 : CertTree := (.dual 9996 [(694,p 0x172d2816938b4984a4a34618830c2),(139,p 0x5cb4a04a4e34618830c2)] [])
theorem t107825_ok : checkTreeNode 12 85 11 [2,1,0,6,9,8,10,4,0,7,5] [] [] t107825 = true := by
  decide +kernel
def t107824 : CertTree := (.conflictDup 1 4 4 6)
theorem t107824_ok : checkTreeNode 12 85 11 [2,1,10,6,9,8,0,4,0,7,5] [] [] t107824 = true := by
  decide +kernel
def t107823 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t107823_ok : checkTreeNode 12 85 11 [2,1,0,6,9,8,0,4,0,7,5] [10] [] t107823 = true := by
  decide +kernel
def t69855 : CertTree := (.dual 6 [(1,p 0x1320e60e728d24418820c2)] [])
theorem t69855_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,0,4,9,7,5] [] [] t69855 = true := by
  decide +kernel
def t69854 : CertTree := (.dual 33 [(2,p 0x5cb4a05a4e2d2612929134618830c2),(2,p 0xa92940b1c318818c2),(1,p 0x1294891c318818c2)] [])
theorem t69854_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,9,4,0,7,5] [] [] t69854 = true := by
  decide +kernel
def t69853 : CertTree := (.branch false t107847 [(2,t107848),(6,t107849),(8,t107850)])
theorem t69853_ok : checkTreeNode 12 85 10 [2,1,0,9,8,6,0,4,0,7,5] [] [] t69853 = true := by
  dsimp only [t69853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107847_ok,t107848_ok,t107849_ok,t107850_ok]
  decide +kernel
def t69852 : CertTree := (.conflictDup 0 3 9 11)
theorem t69852_ok : checkTreeNode 12 85 10 [2,1,9,0,8,6,0,4,0,7,5] [] [] t69852 = true := by
  decide +kernel
def t69851 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t69851_ok : checkTreeNode 12 85 10 [2,1,0,0,8,6,0,4,0,7,5] [9] [] t69851 = true := by
  decide +kernel
def t69850 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t69850_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,0,4,9,7,5] [] [] t69850 = true := by
  decide +kernel
def t69849 : CertTree := (.branch false t107843 [(2,t107844),(4,t107845),(8,t107846)])
theorem t69849_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,9,4,0,7,5] [] [] t69849 = true := by
  dsimp only [t69849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107843_ok,t107844_ok,t107845_ok,t107846_ok]
  decide +kernel
def t69848 : CertTree := (.branch false t107839 [(2,t107840),(6,t107841),(8,t107842)])
theorem t69848_ok : checkTreeNode 12 85 10 [2,1,0,8,9,6,0,4,0,7,5] [] [] t69848 = true := by
  dsimp only [t69848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107839_ok,t107840_ok,t107841_ok,t107842_ok]
  decide +kernel
def t69847 : CertTree := (.conflictDup 0 3 9 11)
theorem t69847_ok : checkTreeNode 12 85 10 [2,1,9,8,0,6,0,4,0,7,5] [] [] t69847 = true := by
  decide +kernel
def t69846 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t69846_ok : checkTreeNode 12 85 10 [2,1,0,8,0,6,0,4,0,7,5] [9] [] t69846 = true := by
  decide +kernel
def t69845 : CertTree := (.branch false t107835 [(2,t107836),(3,t107837),(6,t107838)])
theorem t69845_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,0,4,9,7,5] [] [] t69845 = true := by
  dsimp only [t69845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107835_ok,t107836_ok,t107837_ok,t107838_ok]
  decide +kernel
def t69844 : CertTree := (.branch false t107831 [(2,t107832),(3,t107833),(8,t107834)])
theorem t69844_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,9,4,0,7,5] [] [] t69844 = true := by
  dsimp only [t69844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107831_ok,t107832_ok,t107833_ok,t107834_ok]
  decide +kernel
def t69843 : CertTree := (.branch false t107827 [(2,t107828),(6,t107829),(8,t107830)])
theorem t69843_ok : checkTreeNode 12 85 10 [2,1,0,9,6,8,0,4,0,7,5] [] [] t69843 = true := by
  dsimp only [t69843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107827_ok,t107828_ok,t107829_ok,t107830_ok]
  decide +kernel
def t69842 : CertTree := (.conflictDup 0 3 9 11)
theorem t69842_ok : checkTreeNode 12 85 10 [2,1,9,0,6,8,0,4,0,7,5] [] [] t69842 = true := by
  decide +kernel
def t69841 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t69841_ok : checkTreeNode 12 85 10 [2,1,0,0,6,8,0,4,0,7,5] [9] [] t69841 = true := by
  decide +kernel
def t69840 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] [])
theorem t69840_ok : checkTreeNode 12 85 10 [2,1,0,6,0,8,0,4,9,7,5] [] [] t69840 = true := by
  decide +kernel
def t69839 : CertTree := (.dual 9999 [(833,p 0x5cb4a0524e25262239482c518828c2),(417,p 0x2e525025271a314824418820c2)] [])
theorem t69839_ok : checkTreeNode 12 85 10 [2,1,0,6,0,8,9,4,0,7,5] [] [] t69839 = true := by
  decide +kernel
def t69838 : CertTree := (.branch false t107823 [(2,t107824),(6,t107825),(8,t107826)])
theorem t69838_ok : checkTreeNode 12 85 10 [2,1,0,6,9,8,0,4,0,7,5] [] [] t69838 = true := by
  dsimp only [t69838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107823_ok,t107824_ok,t107825_ok,t107826_ok]
  decide +kernel
def t69837 : CertTree := (.conflictDup 0 3 9 11)
theorem t69837_ok : checkTreeNode 12 85 10 [2,1,9,6,0,8,0,4,0,7,5] [] [] t69837 = true := by
  decide +kernel
def t69836 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t69836_ok : checkTreeNode 12 85 10 [2,1,0,6,0,8,0,4,0,7,5] [9] [] t69836 = true := by
  decide +kernel
def t37443 : CertTree := (.conflictDup 7 9 9 11)
theorem t37443_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,0,4,8,7,5] [] [] t37443 = true := by
  decide +kernel
def t37442 : CertTree := (.conflictDup 6 8 9 11)
theorem t37442_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,8,4,0,7,5] [] [] t37442 = true := by
  decide +kernel
def t37441 : CertTree := (.branch false t69851 [(2,t69852),(3,t69853),(6,t69854),(8,t69855)])
theorem t37441_ok : checkTreeNode 12 85 9 [2,1,0,0,8,6,0,4,0,7,5] [] [] t37441 = true := by
  dsimp only [t37441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69851_ok,t69852_ok,t69853_ok,t69854_ok,t69855_ok]
  decide +kernel
def t37440 : CertTree := (.branch false t69846 [(2,t69847),(4,t69848),(6,t69849),(8,t69850)])
theorem t37440_ok : checkTreeNode 12 85 9 [2,1,0,8,0,6,0,4,0,7,5] [] [] t37440 = true := by
  dsimp only [t37440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69846_ok,t69847_ok,t69848_ok,t69849_ok,t69850_ok]
  decide +kernel
def t37439 : CertTree := (.dual 8 [(1,p 0xb94941120e61a58841842082102),(1,p 0x264a5020e71a2108),(1,p 0x4a521ce71a2108),(1,p 0x1ce7162108)] [])
theorem t37439_ok : checkTreeNode 12 85 9 [2,1,8,0,0,6,0,4,0,7,5] [] [] t37439 = true := by
  decide +kernel
def t37438 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t37438_ok : checkTreeNode 12 85 9 [2,1,0,0,0,6,0,4,0,7,5] [8] [] t37438 = true := by
  decide +kernel
def t37437 : CertTree := (.conflictDup 4 6 9 11)
theorem t37437_ok : checkTreeNode 12 85 9 [2,1,0,0,7,6,0,4,0,8,5] [] [] t37437 = true := by
  decide +kernel
def t37436 : CertTree := (.dual 9 [(1,p 0x172d4916a41524e610728d2c518828c2)] [])
theorem t37436_ok : checkTreeNode 12 85 9 [2,1,0,0,7,6,0,4,8,0,5] [] [] t37436 = true := by
  decide +kernel
def t37435 : CertTree := (.dual 10001 [(417,p 0x175cb4a05a4e2d2612929134518828c2),(208,p 0xbae5a502d2712931134518828c2),(1250,p 0x2e992940b1c318818c2),(1667,p 0x5294)] [])
theorem t37435_ok : checkTreeNode 12 85 9 [2,1,0,0,7,6,8,4,0,0,5] [] [] t37435 = true := by
  decide +kernel
def t37434 : CertTree := (.dual 9997 [(294,p 0x175cb4a0b94730939441c834618830c2),(588,p 0x175cb4a0a92730839439c834618828c2),(1177,p 0x2a4a52)] [])
theorem t37434_ok : checkTreeNode 12 85 9 [2,1,0,8,7,6,0,4,0,0,5] [] [] t37434 = true := by
  decide +kernel
def t37433 : CertTree := (.dual 10000 [(769,p 0x175cb4a0990730839468c41852082902),(2308,p 0x2e992940839c2108),(385,p 0x5a94)] [])
theorem t37433_ok : checkTreeNode 12 85 9 [2,1,8,0,7,6,0,4,0,0,5] [] [] t37433 = true := by
  decide +kernel
def t37432 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t37432_ok : checkTreeNode 12 85 9 [2,1,0,0,7,6,0,4,0,0,5] [8] [] t37432 = true := by
  decide +kernel
def t37431 : CertTree := (.conflictDup 7 9 9 11)
theorem t37431_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,0,4,8,7,5] [] [] t37431 = true := by
  decide +kernel
def t37430 : CertTree := (.conflictDup 6 8 9 11)
theorem t37430_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,8,4,0,7,5] [] [] t37430 = true := by
  decide +kernel
def t37429 : CertTree := (.branch false t69841 [(2,t69842),(3,t69843),(6,t69844),(8,t69845)])
theorem t37429_ok : checkTreeNode 12 85 9 [2,1,0,0,6,8,0,4,0,7,5] [] [] t37429 = true := by
  dsimp only [t37429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69841_ok,t69842_ok,t69843_ok,t69844_ok,t69845_ok]
  decide +kernel
def t37428 : CertTree := (.dual 10000 [(741,p 0xb9694154c831439882c518828c2),(370,p 0xb96941344831431882c518828c2),(741,p 0x94a4318c)] [])
theorem t37428_ok : checkTreeNode 12 85 9 [2,1,0,8,6,0,0,4,0,7,5] [] [] t37428 = true := by
  decide +kernel
def t37427 : CertTree := (.dual 9998 [(119,p 0xb9694154c831468c41862083102),(833,p 0xb9694154c831468a41852082902),(119,p 0xb96941344831468a41852082902),(596,p 0x94a479a318a)] [])
theorem t37427_ok : checkTreeNode 12 85 9 [2,1,8,0,6,0,0,4,0,7,5] [] [] t37427 = true := by
  decide +kernel
def t37426 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t37426_ok : checkTreeNode 12 85 9 [2,1,0,0,6,0,0,4,0,7,5] [8] [] t37426 = true := by
  decide +kernel
def t37425 : CertTree := (.conflictDup 4 6 9 11)
theorem t37425_ok : checkTreeNode 12 85 9 [2,1,0,0,6,7,0,4,0,8,5] [] [] t37425 = true := by
  decide +kernel
def t37424 : CertTree := (.dual 9 [(1,p 0x172d4916a41524e610728d2c518828c2)] [])
theorem t37424_ok : checkTreeNode 12 85 9 [2,1,0,0,6,7,0,4,8,0,5] [] [] t37424 = true := by
  decide +kernel
def t37423 : CertTree := (.dual 10001 [(417,p 0x175cb4a05a4e2d2612929134518828c2),(208,p 0xbae5a502d2712931134518828c2),(1250,p 0x2e992940b1c318818c2),(1667,p 0x5294)] [])
theorem t37423_ok : checkTreeNode 12 85 9 [2,1,0,0,6,7,8,4,0,0,5] [] [] t37423 = true := by
  decide +kernel
def t37422 : CertTree := (.dual 9998 [(833,p 0x175cb4a0b92730839441c834618830c2),(1667,p 0x2e4a52)] [])
theorem t37422_ok : checkTreeNode 12 85 9 [2,1,0,8,6,7,0,4,0,0,5] [] [] t37422 = true := by
  decide +kernel
def t37421 : CertTree := (.dual 10000 [(769,p 0x175cb4a0990730839468c41852082902),(2308,p 0x2e992940839c2108),(385,p 0x5a94)] [])
theorem t37421_ok : checkTreeNode 12 85 9 [2,1,8,0,6,7,0,4,0,0,5] [] [] t37421 = true := by
  decide +kernel
def t37420 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t37420_ok : checkTreeNode 12 85 9 [2,1,0,0,6,7,0,4,0,0,5] [8] [] t37420 = true := by
  decide +kernel
def t37419 : CertTree := (.conflictDup 7 9 9 11)
theorem t37419_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,0,4,8,7,5] [] [] t37419 = true := by
  decide +kernel
def t37418 : CertTree := (.conflictDup 6 8 9 11)
theorem t37418_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,8,4,0,7,5] [] [] t37418 = true := by
  decide +kernel
def t37417 : CertTree := (.branch false t69836 [(2,t69837),(4,t69838),(6,t69839),(8,t69840)])
theorem t37417_ok : checkTreeNode 12 85 9 [2,1,0,6,0,8,0,4,0,7,5] [] [] t37417 = true := by
  dsimp only [t37417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69836_ok,t69837_ok,t69838_ok,t69839_ok,t69840_ok]
  decide +kernel
def t37416 : CertTree := (.dual 10001 [(769,p 0xb9694154c831439882c518828c2),(385,p 0xb96941344731431882c518820c2),(384,p 0x94a4318c)] [])
theorem t37416_ok : checkTreeNode 12 85 9 [2,1,0,6,8,0,0,4,0,7,5] [] [] t37416 = true := by
  decide +kernel
def t37415 : CertTree := (.dual 48 [(2,p 0xb9694174d11ca40c51852882942),(1,p 0x2e5a504d13c62902946),(2,p 0x172d282289e3148),(3,p 0x2d292279a2948),(1,p 0x79a294a)] [])
theorem t37415_ok : checkTreeNode 12 85 9 [2,1,8,6,0,0,0,4,0,7,5] [] [] t37415 = true := by
  decide +kernel
def t37414 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t37414_ok : checkTreeNode 12 85 9 [2,1,0,6,0,0,0,4,0,7,5] [8] [] t37414 = true := by
  decide +kernel
def t18846 : CertTree := (.branch false t37438 [(2,t37439),(3,t37440),(4,t37441),(6,t37442),(8,t37443)])
theorem t18846_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,0,4,0,7,5] [] [] t18846 = true := by
  dsimp only [t18846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37438_ok,t37439_ok,t37440_ok,t37441_ok,t37442_ok,t37443_ok]
  decide +kernel
def t18845 : CertTree := (.dual 10001 [(526,p 0x2e5a922d482649cc3cd2c418820c2),(527,p 0x2e5a922d482641cc3cd2c418820c2),(526,p 0x2e5a922d482641cc3cd24418818c2),(526,p 0xa528294a)] [])
theorem t18845_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,0,4,7,0,5] [] [] t18845 = true := by
  decide +kernel
def t18844 : CertTree := (.dual 9996 [(370,p 0x2eb96940b49c5a4c4d134618830c2),(741,p 0x175ca4a04a4e3cd24418820c2),(370,p 0xba64a503491c318818c2)] [])
theorem t18844_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,7,4,0,0,5] [] [] t18844 = true := by
  decide +kernel
def t18843 : CertTree := (.branch false t37432 [(2,t37433),(3,t37434),(6,t37435),(8,t37436),(9,t37437)])
theorem t18843_ok : checkTreeNode 12 85 8 [2,1,0,0,7,6,0,4,0,0,5] [] [] t18843 = true := by
  dsimp only [t18843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37432_ok,t37433_ok,t37434_ok,t37435_ok,t37436_ok,t37437_ok]
  decide +kernel
def t18842 : CertTree := (.dual 10003 [(208,p 0x2eb96941728e622414834618830c2),(209,p 0x2eb96941524e622414834618830c2),(833,p 0x2eb96941320e61e314824418820c2)] [])
theorem t18842_ok : checkTreeNode 12 85 8 [2,1,0,7,0,6,0,4,0,0,5] [] [] t18842 = true := by
  decide +kernel
def t18841 : CertTree := (.dual 9999 [(588,p 0x2eb96941324e62268a41852082902),(588,p 0x2eb96941320e61e68a41842082102),(589,p 0x2e99294111ce61a2108)] [])
theorem t18841_ok : checkTreeNode 12 85 8 [2,1,7,0,0,6,0,4,0,0,5] [] [] t18841 = true := by
  decide +kernel
def t18840 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t18840_ok : checkTreeNode 12 85 8 [2,1,0,0,0,6,0,4,0,0,5] [7] [] t18840 = true := by
  decide +kernel
def t18839 : CertTree := (.branch false t37426 [(2,t37427),(3,t37428),(5,t37429),(6,t37430),(8,t37431)])
theorem t18839_ok : checkTreeNode 12 85 8 [2,1,0,0,6,0,0,4,0,7,5] [] [] t18839 = true := by
  dsimp only [t18839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37426_ok,t37427_ok,t37428_ok,t37429_ok,t37430_ok,t37431_ok]
  decide +kernel
def t18838 : CertTree := (.dual 9 [(1,p 0x2e5a922d482a990628d2c518828c2),(1,p 0xa528318c)] [])
theorem t18838_ok : checkTreeNode 12 85 8 [2,1,0,0,6,0,0,4,7,0,5] [] [] t18838 = true := by
  decide +kernel
def t18837 : CertTree := (.dual 10000 [(185,p 0x2eb96940b49c992628f2c518828c2),(371,p 0x2eb96940a49c990628f2c518828c2),(370,p 0x2eb96940a49c890628d2c518828c2),(555,p 0x175494a078e628b1c318818c2)] [])
theorem t18837_ok : checkTreeNode 12 85 8 [2,1,0,0,6,0,7,4,0,0,5] [] [] t18837 = true := by
  decide +kernel
def t18836 : CertTree := (.branch false t37420 [(2,t37421),(3,t37422),(6,t37423),(8,t37424),(9,t37425)])
theorem t18836_ok : checkTreeNode 12 85 8 [2,1,0,0,6,7,0,4,0,0,5] [] [] t18836 = true := by
  dsimp only [t18836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37420_ok,t37421_ok,t37422_ok,t37423_ok,t37424_ok,t37425_ok]
  decide +kernel
def t18835 : CertTree := (.dual 10002 [(67,p 0x2eb9694174c8314398834618830c2),(671,p 0x2eb9694174c8314398834518828c2),(67,p 0x2eb9694154c8314398834518828c2),(202,p 0x2eb96941344731431882c518828c2),(604,p 0x5494a4318c)] [])
theorem t18835_ok : checkTreeNode 12 85 8 [2,1,0,7,6,0,0,4,0,0,5] [] [] t18835 = true := by
  decide +kernel
def t18834 : CertTree := (.dual 10 [(1,p 0x2eb96941344831468a41852082902),(1,p 0x2e4a523c63182108),(2,p 0x1525291e318c)] [])
theorem t18834_ok : checkTreeNode 12 85 8 [2,1,7,0,6,0,0,4,0,0,5] [] [] t18834 = true := by
  decide +kernel
def t18833 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t18833_ok : checkTreeNode 12 85 8 [2,1,0,0,6,0,0,4,0,0,5] [7] [] t18833 = true := by
  decide +kernel
def t18832 : CertTree := (.branch false t37414 [(2,t37415),(4,t37416),(5,t37417),(6,t37418),(8,t37419)])
theorem t18832_ok : checkTreeNode 12 85 8 [2,1,0,6,0,0,0,4,0,7,5] [] [] t18832 = true := by
  dsimp only [t18832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37414_ok,t37415_ok,t37416_ok,t37417_ok,t37418_ok,t37419_ok]
  decide +kernel
def t18831 : CertTree := (.dual 10004 [(455,p 0x2e5a922d482a9a239482c518828c2),(454,p 0x2e5a922d482689e31482c418820c2),(455,p 0x2e5a922d482689e314824418820c2),(454,p 0x294a1a294a)] [])
theorem t18831_ok : checkTreeNode 12 85 8 [2,1,0,6,0,0,0,4,7,0,5] [] [] t18831 = true := by
  decide +kernel
def t18830 : CertTree := (.dual 16 [(1,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb94940949c89e314824418820c2)] [])
theorem t18830_ok : checkTreeNode 12 85 8 [2,1,0,6,0,0,7,4,0,0,5] [] [] t18830 = true := by
  decide +kernel
def t18829 : CertTree := (.dual 10003 [(208,p 0x2eb96941728e622414834618830c2),(209,p 0x2eb96941524e622414834618830c2),(833,p 0x2eb96941320e61e314824418820c2)] [])
theorem t18829_ok : checkTreeNode 12 85 8 [2,1,0,6,0,7,0,4,0,0,5] [] [] t18829 = true := by
  decide +kernel
def t18828 : CertTree := (.dual 10002 [(67,p 0x2eb9694174c8314398834618830c2),(671,p 0x2eb9694174c8314398834518828c2),(67,p 0x2eb9694154c8314398834518828c2),(202,p 0x2eb96941344731431882c518828c2),(604,p 0x5494a4318c)] [])
theorem t18828_ok : checkTreeNode 12 85 8 [2,1,0,6,7,0,0,4,0,0,5] [] [] t18828 = true := by
  decide +kernel
def t18827 : CertTree := (.dual 48 [(2,p 0x2eb9694174d11ca40c51852882942),(1,p 0xbae5a504d13c62902946),(2,p 0x5d72d282289e3148),(3,p 0x172d292279a2948),(1,p 0xb52879a294a)] [])
theorem t18827_ok : checkTreeNode 12 85 8 [2,1,7,6,0,0,0,4,0,0,5] [] [] t18827 = true := by
  decide +kernel
def t18826 : CertTree := (.dual 48 [(2,p 0x5d72d282e9a2394834518828c2),(1,p 0x5d72d282689e31482c418820c2),(2,p 0x5d72d282289e314824418820c2),(3,p 0x172d292279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t18826_ok : checkTreeNode 12 85 8 [2,1,0,6,0,0,0,4,0,0,5] [7] [] t18826 = true := by
  decide +kernel
def t8762 : CertTree := (.dual 9997 [(370,p 0x5cb5245a9055344d2c418820c2),(741,p 0x5cb5245a904d13cd2c418820c2),(370,p 0x5cb5245a904d13cd24418820c2),(371,p 0x294a1a294a)] [])
theorem t8762_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,0,4,6,0,5] [] [] t8762 = true := by
  decide +kernel
def t8761 : CertTree := (.dual 10001 [(455,p 0x5d72d2816939544f34518828c2),(454,p 0x5d72d2816939344f2c518828c2),(455,p 0xb92948f2c91c318818c2)] [])
theorem t8761_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,6,4,0,0,5] [] [] t8761 = true := by
  decide +kernel
def t8760 : CertTree := (.branch false t18840 [(2,t18841),(3,t18842),(4,t18843),(6,t18844),(8,t18845),(9,t18846)])
theorem t8760_ok : checkTreeNode 12 85 7 [2,1,0,0,0,6,0,4,0,0,5] [] [] t8760 = true := by
  dsimp only [t8760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18840_ok,t18841_ok,t18842_ok,t18843_ok,t18844_ok,t18845_ok,t18846_ok]
  decide +kernel
def t8759 : CertTree := (.branch false t18833 [(2,t18834),(3,t18835),(5,t18836),(6,t18837),(8,t18838),(9,t18839)])
theorem t8759_ok : checkTreeNode 12 85 7 [2,1,0,0,6,0,0,4,0,0,5] [] [] t8759 = true := by
  dsimp only [t8759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18833_ok,t18834_ok,t18835_ok,t18836_ok,t18837_ok,t18838_ok,t18839_ok]
  decide +kernel
def t8758 : CertTree := (.branch false t18826 [(2,t18827),(4,t18828),(5,t18829),(6,t18830),(8,t18831),(9,t18832)])
theorem t8758_ok : checkTreeNode 12 85 7 [2,1,0,6,0,0,0,4,0,0,5] [] [] t8758 = true := by
  dsimp only [t8758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18826_ok,t18827_ok,t18828_ok,t18829_ok,t18830_ok,t18831_ok,t18832_ok]
  decide +kernel
end Pure12L85
