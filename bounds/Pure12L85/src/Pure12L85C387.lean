import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t179636 : CertTree := (.conflictDup 3 6 7 10)
theorem t179636_ok : checkTreeNode 12 85 13 [2,1,0,8,10,5,9,12,4,7,6] [] [] t179636 = true := by
  decide +kernel
def t179635 : CertTree := (.conflictDup 1 3 9 11)
theorem t179635_ok : checkTreeNode 12 85 13 [2,1,12,8,10,5,9,0,4,7,6] [] [] t179635 = true := by
  decide +kernel
def t179634 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t179634_ok : checkTreeNode 12 85 13 [2,1,0,8,10,5,9,0,4,7,6] [12] [] t179634 = true := by
  decide +kernel
def t147268 : CertTree := (.branch false t179634 [(2,t179635),(7,t179636)])
theorem t147268_ok : checkTreeNode 12 85 12 [2,1,0,8,10,5,9,0,4,7,6] [] [] t147268 = true := by
  dsimp only [t147268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179634_ok,t179635_ok,t179636_ok]
  decide +kernel
def t107910 : CertTree := (.conflictDup 5 7 7 9)
theorem t107910_ok : checkTreeNode 12 85 11 [2,1,0,8,0,5,9,10,4,7,6] [] [] t107910 = true := by
  decide +kernel
def t107909 : CertTree := (.advance 8 10 t147268)
theorem t107909_ok : checkTreeNode 12 85 11 [2,1,0,8,10,5,9,0,4,7,6] [] [] t107909 = true := by
  dsimp only [t107909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147268_ok]
  decide +kernel
def t107908 : CertTree := (.conflictDup 0 3 9 11)
theorem t107908_ok : checkTreeNode 12 85 11 [2,1,10,8,0,5,9,0,4,7,6] [] [] t107908 = true := by
  decide +kernel
def t107907 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107907_ok : checkTreeNode 12 85 11 [2,1,0,8,0,5,9,0,4,7,6] [10] [] t107907 = true := by
  decide +kernel
def t107822 : CertTree := (.conflictDup 4 6 8 10)
theorem t107822_ok : checkTreeNode 12 85 11 [2,1,0,0,8,7,9,4,10,5,6] [] [] t107822 = true := by
  decide +kernel
def t107821 : CertTree := (.dual 9996 [(694,p 0x172d2816938b4984a4a34618830c2),(139,p 0x5cb4a04a4e34618830c2)] [])
theorem t107821_ok : checkTreeNode 12 85 11 [2,1,0,10,8,7,9,4,0,5,6] [] [] t107821 = true := by
  decide +kernel
def t107820 : CertTree := (.conflictDup 1 3 9 11)
theorem t107820_ok : checkTreeNode 12 85 11 [2,1,10,0,8,7,9,4,0,5,6] [] [] t107820 = true := by
  decide +kernel
def t107819 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t107819_ok : checkTreeNode 12 85 11 [2,1,0,0,8,7,9,4,0,5,6] [10] [] t107819 = true := by
  decide +kernel
def t107818 : CertTree := (.conflictDup 4 6 8 10)
theorem t107818_ok : checkTreeNode 12 85 11 [2,1,0,9,8,7,0,4,10,5,6] [] [] t107818 = true := by
  decide +kernel
def t107817 : CertTree := (.conflictDup 3 5 5 7)
theorem t107817_ok : checkTreeNode 12 85 11 [2,1,0,9,8,7,10,4,0,5,6] [] [] t107817 = true := by
  decide +kernel
def t107816 : CertTree := (.conflictDup 1 3 9 11)
theorem t107816_ok : checkTreeNode 12 85 11 [2,1,10,9,8,7,0,4,0,5,6] [] [] t107816 = true := by
  decide +kernel
def t107815 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t107815_ok : checkTreeNode 12 85 11 [2,1,0,9,8,7,0,4,0,5,6] [10] [] t107815 = true := by
  decide +kernel
def t107814 : CertTree := (.dual 6 [(1,p 0x4c839839ca24418820c2)] [])
theorem t107814_ok : checkTreeNode 12 85 11 [2,1,0,8,9,7,0,4,10,5,6] [] [] t107814 = true := by
  decide +kernel
def t107813 : CertTree := (.conflictDup 3 5 5 7)
theorem t107813_ok : checkTreeNode 12 85 11 [2,1,0,8,9,7,10,4,0,5,6] [] [] t107813 = true := by
  decide +kernel
def t107812 : CertTree := (.conflictDup 1 3 9 11)
theorem t107812_ok : checkTreeNode 12 85 11 [2,1,10,8,9,7,0,4,0,5,6] [] [] t107812 = true := by
  decide +kernel
def t107811 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t107811_ok : checkTreeNode 12 85 11 [2,1,0,8,9,7,0,4,0,5,6] [10] [] t107811 = true := by
  decide +kernel
def t107810 : CertTree := (.conflictDup 5 8 8 11)
theorem t107810_ok : checkTreeNode 12 85 11 [2,1,0,0,7,8,9,4,10,5,6] [] [] t107810 = true := by
  decide +kernel
def t107809 : CertTree := (.conflictDup 3 5 5 7)
theorem t107809_ok : checkTreeNode 12 85 11 [2,1,0,10,7,8,9,4,0,5,6] [] [] t107809 = true := by
  decide +kernel
def t107808 : CertTree := (.conflictDup 1 3 9 11)
theorem t107808_ok : checkTreeNode 12 85 11 [2,1,10,0,7,8,9,4,0,5,6] [] [] t107808 = true := by
  decide +kernel
def t107807 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t107807_ok : checkTreeNode 12 85 11 [2,1,0,0,7,8,9,4,0,5,6] [10] [] t107807 = true := by
  decide +kernel
def t107806 : CertTree := (.conflictDup 4 6 8 10)
theorem t107806_ok : checkTreeNode 12 85 11 [2,1,0,9,7,8,0,4,10,5,6] [] [] t107806 = true := by
  decide +kernel
def t107805 : CertTree := (.dual 9996 [(694,p 0x172d2816938b4984a4a34618830c2),(139,p 0x5cb4a04a4e34618830c2)] [])
theorem t107805_ok : checkTreeNode 12 85 11 [2,1,0,9,7,8,10,4,0,5,6] [] [] t107805 = true := by
  decide +kernel
def t107804 : CertTree := (.conflictDup 1 3 9 11)
theorem t107804_ok : checkTreeNode 12 85 11 [2,1,10,9,7,8,0,4,0,5,6] [] [] t107804 = true := by
  decide +kernel
def t107803 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t107803_ok : checkTreeNode 12 85 11 [2,1,0,9,7,8,0,4,0,5,6] [10] [] t107803 = true := by
  decide +kernel
def t69915 : CertTree := (.conflictDup 7 9 9 11)
theorem t69915_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,5,9,4,7,6] [] [] t69915 = true := by
  decide +kernel
def t69914 : CertTree := (.conflictDup 4 6 8 11)
theorem t69914_ok : checkTreeNode 12 85 10 [2,1,0,0,8,9,5,0,4,7,6] [] [] t69914 = true := by
  decide +kernel
def t69913 : CertTree := (.conflictDup 3 5 8 11)
theorem t69913_ok : checkTreeNode 12 85 10 [2,1,0,9,8,0,5,0,4,7,6] [] [] t69913 = true := by
  decide +kernel
def t69912 : CertTree := (.dual 11 [(2,p 0x264a0e3c731458841842082102),(1,p 0x26420e3c63142108)] [])
theorem t69912_ok : checkTreeNode 12 85 10 [2,1,9,0,8,0,5,0,4,7,6] [] [] t69912 = true := by
  decide +kernel
def t69911 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t69911_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,5,0,4,7,6] [9] [] t69911 = true := by
  decide +kernel
def t69910 : CertTree := (.conflictDup 7 9 9 11)
theorem t69910_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,0,9,4,7,6] [] [] t69910 = true := by
  decide +kernel
def t69909 : CertTree := (.branch false t107907 [(2,t107908),(4,t107909),(7,t107910)])
theorem t69909_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,9,0,4,7,6] [] [] t69909 = true := by
  dsimp only [t69909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107907_ok,t107908_ok,t107909_ok,t107910_ok]
  decide +kernel
def t69908 : CertTree := (.conflictDup 3 5 8 11)
theorem t69908_ok : checkTreeNode 12 85 10 [2,1,0,8,9,5,0,0,4,7,6] [] [] t69908 = true := by
  decide +kernel
def t69907 : CertTree := (.conflictDup 2 4 8 11)
theorem t69907_ok : checkTreeNode 12 85 10 [2,1,9,8,0,5,0,0,4,7,6] [] [] t69907 = true := by
  decide +kernel
def t69906 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t69906_ok : checkTreeNode 12 85 10 [2,1,0,8,0,5,0,0,4,7,6] [9] [] t69906 = true := by
  decide +kernel
def t69905 : CertTree := (.conflictDup 7 9 9 11)
theorem t69905_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,8,9,4,7,6] [] [] t69905 = true := by
  decide +kernel
def t69904 : CertTree := (.conflictDup 5 7 8 11)
theorem t69904_ok : checkTreeNode 12 85 10 [2,1,0,0,5,9,8,0,4,7,6] [] [] t69904 = true := by
  decide +kernel
def t69903 : CertTree := (.dual 10000 [(556,p 0x2e520e4c831439882c518828c2),(555,p 0x2e520e44731439882c518828c2)] [])
theorem t69903_ok : checkTreeNode 12 85 10 [2,1,0,9,5,0,8,0,4,7,6] [] [] t69903 = true := by
  decide +kernel
def t69902 : CertTree := (.dual 11 [(2,p 0x264a0e3c731458841842082102),(1,p 0x26420e3c63142108)] [])
theorem t69902_ok : checkTreeNode 12 85 10 [2,1,9,0,5,0,8,0,4,7,6] [] [] t69902 = true := by
  decide +kernel
def t69901 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t69901_ok : checkTreeNode 12 85 10 [2,1,0,0,5,0,8,0,4,7,6] [9] [] t69901 = true := by
  decide +kernel
def t69835 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t69835_ok : checkTreeNode 12 85 10 [2,1,0,0,0,7,8,4,9,5,6] [] [] t69835 = true := by
  decide +kernel
def t69834 : CertTree := (.dual 10003 [(385,p 0x2e5a502d2714931134618828c2),(769,p 0x172d2812938d24418820c2),(384,p 0x1294891c318818c2)] [])
theorem t69834_ok : checkTreeNode 12 85 10 [2,1,0,0,9,7,8,4,0,5,6] [] [] t69834 = true := by
  decide +kernel
def t69833 : CertTree := (.dual 10000 [(667,p 0x5cb4a0524e25262239482c518828c2),(666,p 0x2e525025271e314824418820c2)] [])
theorem t69833_ok : checkTreeNode 12 85 10 [2,1,0,9,0,7,8,4,0,5,6] [] [] t69833 = true := by
  decide +kernel
def t69832 : CertTree := (.conflictDup 0 3 6 8)
theorem t69832_ok : checkTreeNode 12 85 10 [2,1,9,0,0,7,8,4,0,5,6] [] [] t69832 = true := by
  decide +kernel
def t69831 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t69831_ok : checkTreeNode 12 85 10 [2,1,0,0,0,7,8,4,0,5,6] [9] [] t69831 = true := by
  decide +kernel
def t69830 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t69830_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,0,4,9,5,6] [] [] t69830 = true := by
  decide +kernel
def t69829 : CertTree := (.branch false t107819 [(2,t107820),(3,t107821),(8,t107822)])
theorem t69829_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,9,4,0,5,6] [] [] t69829 = true := by
  dsimp only [t69829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107819_ok,t107820_ok,t107821_ok,t107822_ok]
  decide +kernel
def t69828 : CertTree := (.branch false t107815 [(2,t107816),(6,t107817),(8,t107818)])
theorem t69828_ok : checkTreeNode 12 85 10 [2,1,0,9,8,7,0,4,0,5,6] [] [] t69828 = true := by
  dsimp only [t69828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107815_ok,t107816_ok,t107817_ok,t107818_ok]
  decide +kernel
def t69827 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t69827_ok : checkTreeNode 12 85 10 [2,1,9,0,8,7,0,4,0,5,6] [] [] t69827 = true := by
  decide +kernel
def t69826 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t69826_ok : checkTreeNode 12 85 10 [2,1,0,0,8,7,0,4,0,5,6] [9] [] t69826 = true := by
  decide +kernel
def t69825 : CertTree := (.dual 10002 [(333,p 0x1524e622394824418820c2),(1334,p 0x1120e61e314824418820c2)] [])
theorem t69825_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,0,4,9,5,6] [] [] t69825 = true := by
  decide +kernel
def t69824 : CertTree := (.dual 10003 [(417,p 0x5cb4a05a4e292622414834618830c2),(625,p 0x2e5a5025271e314824418820c2),(208,p 0x1729281e314824418820c2)] [])
theorem t69824_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,9,4,0,5,6] [] [] t69824 = true := by
  decide +kernel
def t69823 : CertTree := (.branch false t107811 [(2,t107812),(6,t107813),(8,t107814)])
theorem t69823_ok : checkTreeNode 12 85 10 [2,1,0,8,9,7,0,4,0,5,6] [] [] t69823 = true := by
  dsimp only [t69823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107811_ok,t107812_ok,t107813_ok,t107814_ok]
  decide +kernel
def t69822 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc3462902946),(1666,p 0x739c294a),(1667,p 0x39ce)] [])
theorem t69822_ok : checkTreeNode 12 85 10 [2,1,9,8,0,7,0,4,0,5,6] [] [] t69822 = true := by
  decide +kernel
def t69821 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t69821_ok : checkTreeNode 12 85 10 [2,1,0,8,0,7,0,4,0,5,6] [9] [] t69821 = true := by
  decide +kernel
def t69820 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t69820_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,0,4,9,5,6] [] [] t69820 = true := by
  decide +kernel
def t69819 : CertTree := (.branch false t107807 [(2,t107808),(3,t107809),(8,t107810)])
theorem t69819_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,9,4,0,5,6] [] [] t69819 = true := by
  dsimp only [t69819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107807_ok,t107808_ok,t107809_ok,t107810_ok]
  decide +kernel
def t69818 : CertTree := (.branch false t107803 [(2,t107804),(6,t107805),(8,t107806)])
theorem t69818_ok : checkTreeNode 12 85 10 [2,1,0,9,7,8,0,4,0,5,6] [] [] t69818 = true := by
  dsimp only [t69818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107803_ok,t107804_ok,t107805_ok,t107806_ok]
  decide +kernel
def t69817 : CertTree := (.dual 9 [(1,p 0x5cb4a0990730839468a41852082902),(2,p 0x94a439ce)] [])
theorem t69817_ok : checkTreeNode 12 85 10 [2,1,9,0,7,8,0,4,0,5,6] [] [] t69817 = true := by
  decide +kernel
def t69816 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t69816_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,0,4,0,5,6] [9] [] t69816 = true := by
  decide +kernel
def t37485 : CertTree := (.conflictDup 6 8 9 11)
theorem t37485_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,5,8,4,7,6] [] [] t37485 = true := by
  decide +kernel
def t37484 : CertTree := (.conflictDup 5 7 9 11)
theorem t37484_ok : checkTreeNode 12 85 9 [2,1,0,0,0,8,5,0,4,7,6] [] [] t37484 = true := by
  decide +kernel
def t37483 : CertTree := (.branch false t69911 [(2,t69912),(3,t69913),(5,t69914),(7,t69915)])
theorem t37483_ok : checkTreeNode 12 85 9 [2,1,0,0,8,0,5,0,4,7,6] [] [] t37483 = true := by
  dsimp only [t37483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69911_ok,t69912_ok,t69913_ok,t69914_ok,t69915_ok]
  decide +kernel
def t37482 : CertTree := (.dual 9 [(1,p 0x5ca41c99e39482c518828c2)] [])
theorem t37482_ok : checkTreeNode 12 85 9 [2,1,0,8,0,0,5,0,4,7,6] [] [] t37482 = true := by
  decide +kernel
def t37481 : CertTree := (.conflictDup 0 3 8 10)
theorem t37481_ok : checkTreeNode 12 85 9 [2,1,8,0,0,0,5,0,4,7,6] [] [] t37481 = true := by
  decide +kernel
def t37480 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t37480_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,5,0,4,7,6] [8] [] t37480 = true := by
  decide +kernel
def t37479 : CertTree := (.conflictDup 5 7 8 10)
theorem t37479_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,5,0,4,8,6] [] [] t37479 = true := by
  decide +kernel
def t37478 : CertTree := (.conflictDup 5 7 7 9)
theorem t37478_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,5,8,4,0,6] [] [] t37478 = true := by
  decide +kernel
def t37477 : CertTree := (.dual 10003 [(667,p 0x172d492e5a0e250612828f34618830c2),(666,p 0x5cb524990838b1c318818c2)] [])
theorem t37477_ok : checkTreeNode 12 85 9 [2,1,0,0,8,7,5,0,4,0,6] [] [] t37477 = true := by
  decide +kernel
def t37476 : CertTree := (.dual 10002 [(833,p 0x172d492a4a0e25061e394824418820c2),(834,p 0x172d49264a0e21061e394824418820c2)] [])
theorem t37476_ok : checkTreeNode 12 85 9 [2,1,0,8,0,7,5,0,4,0,6] [] [] t37476 = true := by
  decide +kernel
def t37475 : CertTree := (.dual 10001 [(833,p 0x172d49264a0e21061e58841842082102),(834,p 0xb96a49325071e58841842082102),(833,p 0x2e5a924c841c6922106),(1667,p 0x294a)] [])
theorem t37475_ok : checkTreeNode 12 85 9 [2,1,8,0,0,7,5,0,4,0,6] [] [] t37475 = true := by
  decide +kernel
def t37474 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t37474_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,5,0,4,0,6] [8] [] t37474 = true := by
  decide +kernel
def t37473 : CertTree := (.dual 6 [(1,p 0x2641cc3cd24418820c2)] [])
theorem t37473_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,0,8,4,7,6] [] [] t37473 = true := by
  decide +kernel
def t37472 : CertTree := (.conflictDup 5 7 9 11)
theorem t37472_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,8,0,4,7,6] [] [] t37472 = true := by
  decide +kernel
def t37471 : CertTree := (.conflictDup 4 6 9 11)
theorem t37471_ok : checkTreeNode 12 85 9 [2,1,0,0,8,5,0,0,4,7,6] [] [] t37471 = true := by
  decide +kernel
def t37470 : CertTree := (.branch false t69906 [(2,t69907),(4,t69908),(6,t69909),(7,t69910)])
theorem t37470_ok : checkTreeNode 12 85 9 [2,1,0,8,0,5,0,0,4,7,6] [] [] t37470 = true := by
  dsimp only [t37470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69906_ok,t69907_ok,t69908_ok,t69909_ok,t69910_ok]
  decide +kernel
def t37469 : CertTree := (.conflictDup 0 3 8 10)
theorem t37469_ok : checkTreeNode 12 85 9 [2,1,8,0,0,5,0,0,4,7,6] [] [] t37469 = true := by
  decide +kernel
def t37468 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t37468_ok : checkTreeNode 12 85 9 [2,1,0,0,0,5,0,0,4,7,6] [8] [] t37468 = true := by
  decide +kernel
def t37467 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t37467_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,0,8,4,7,6] [] [] t37467 = true := by
  decide +kernel
def t37466 : CertTree := (.branch false t69901 [(2,t69902),(3,t69903),(5,t69904),(7,t69905)])
theorem t37466_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,8,0,4,7,6] [] [] t37466 = true := by
  dsimp only [t37466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69901_ok,t69902_ok,t69903_ok,t69904_ok,t69905_ok]
  decide +kernel
def t37465 : CertTree := (.conflictDup 4 6 9 11)
theorem t37465_ok : checkTreeNode 12 85 9 [2,1,0,0,5,8,0,0,4,7,6] [] [] t37465 = true := by
  decide +kernel
def t37464 : CertTree := (.conflictDup 3 5 9 11)
theorem t37464_ok : checkTreeNode 12 85 9 [2,1,0,8,5,0,0,0,4,7,6] [] [] t37464 = true := by
  decide +kernel
def t37463 : CertTree := (.conflictDup 0 3 8 10)
theorem t37463_ok : checkTreeNode 12 85 9 [2,1,8,0,5,0,0,0,4,7,6] [] [] t37463 = true := by
  decide +kernel
def t37462 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t37462_ok : checkTreeNode 12 85 9 [2,1,0,0,5,0,0,0,4,7,6] [8] [] t37462 = true := by
  decide +kernel
def t37413 : CertTree := (.dual 48 [(2,p 0x2e49cc44f34518828c2),(1,p 0x2641cc3cd2c418820c2),(2,p 0x2241cc3cd24418820c2),(3,p 0x2239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t37413_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,0,4,8,5,6] [] [] t37413 = true := by
  decide +kernel
def t37412 : CertTree := (.branch false t69831 [(2,t69832),(3,t69833),(4,t69834),(8,t69835)])
theorem t37412_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,8,4,0,5,6] [] [] t37412 = true := by
  dsimp only [t37412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69831_ok,t69832_ok,t69833_ok,t69834_ok,t69835_ok]
  decide +kernel
def t37411 : CertTree := (.branch false t69826 [(2,t69827),(3,t69828),(6,t69829),(8,t69830)])
theorem t37411_ok : checkTreeNode 12 85 9 [2,1,0,0,8,7,0,4,0,5,6] [] [] t37411 = true := by
  dsimp only [t37411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69826_ok,t69827_ok,t69828_ok,t69829_ok,t69830_ok]
  decide +kernel
def t37410 : CertTree := (.branch false t69821 [(2,t69822),(4,t69823),(6,t69824),(8,t69825)])
theorem t37410_ok : checkTreeNode 12 85 9 [2,1,0,8,0,7,0,4,0,5,6] [] [] t37410 = true := by
  dsimp only [t37410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69821_ok,t69822_ok,t69823_ok,t69824_ok,t69825_ok]
  decide +kernel
def t37409 : CertTree := (.conflictDup 0 3 9 11)
theorem t37409_ok : checkTreeNode 12 85 9 [2,1,8,0,0,7,0,4,0,5,6] [] [] t37409 = true := by
  decide +kernel
def t37408 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t37408_ok : checkTreeNode 12 85 9 [2,1,0,0,0,7,0,4,0,5,6] [8] [] t37408 = true := by
  decide +kernel
def t37407 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t37407_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,0,4,8,5,6] [] [] t37407 = true := by
  decide +kernel
def t37406 : CertTree := (.dual 10000 [(833,p 0xb96940a49c890628d2c518828c2),(417,p 0xb96940a49c890628d24418820c2),(1250,p 0x318c)] [])
theorem t37406_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,8,4,0,5,6] [] [] t37406 = true := by
  decide +kernel
def t37405 : CertTree := (.branch false t69816 [(2,t69817),(3,t69818),(6,t69819),(8,t69820)])
theorem t37405_ok : checkTreeNode 12 85 9 [2,1,0,0,7,8,0,4,0,5,6] [] [] t37405 = true := by
  dsimp only [t37405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69816_ok,t69817_ok,t69818_ok,t69819_ok,t69820_ok]
  decide +kernel
def t37404 : CertTree := (.dual 10000 [(833,p 0xb96941544831431882c518828c2),(417,p 0xb969415448314318824418820c2),(1250,p 0x318c)] [])
theorem t37404_ok : checkTreeNode 12 85 9 [2,1,0,8,7,0,0,4,0,5,6] [] [] t37404 = true := by
  decide +kernel
def t37403 : CertTree := (.conflictDup 0 3 9 11)
theorem t37403_ok : checkTreeNode 12 85 9 [2,1,8,0,7,0,0,4,0,5,6] [] [] t37403 = true := by
  decide +kernel
def t37402 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t37402_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,0,4,0,5,6] [8] [] t37402 = true := by
  decide +kernel
def t18874 : CertTree := (.branch false t37480 [(2,t37481),(3,t37482),(4,t37483),(5,t37484),(7,t37485)])
theorem t18874_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,5,0,4,7,6] [] [] t18874 = true := by
  dsimp only [t18874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37480_ok,t37481_ok,t37482_ok,t37483_ok,t37484_ok,t37485_ok]
  decide +kernel
def t18873 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f34518828c2),(1,p 0x172d4916a4113cd2c418820c2),(2,p 0x172d4916a4113cd24418820c2),(3,p 0xb96a48f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t18873_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,5,7,4,0,6] [] [] t18873 = true := by
  decide +kernel
def t18872 : CertTree := (.branch false t37474 [(2,t37475),(3,t37476),(4,t37477),(7,t37478),(9,t37479)])
theorem t18872_ok : checkTreeNode 12 85 8 [2,1,0,0,0,7,5,0,4,0,6] [] [] t18872 = true := by
  dsimp only [t18872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37474_ok,t37475_ok,t37476_ok,t37477_ok,t37478_ok,t37479_ok]
  decide +kernel
def t18871 : CertTree := (.dual 10000 [(833,p 0x2e5a925ca41c98e628f2c518828c2),(834,p 0x2e5a924c841c78e628b1c318818c2)] [])
theorem t18871_ok : checkTreeNode 12 85 8 [2,1,0,0,7,0,5,0,4,0,6] [] [] t18871 = true := by
  decide +kernel
def t18870 : CertTree := (.dual 8 [(1,p 0x2e5a925ca41c89e39482c518820c2),(1,p 0xa528318c)] [])
theorem t18870_ok : checkTreeNode 12 85 8 [2,1,0,7,0,0,5,0,4,0,6] [] [] t18870 = true := by
  decide +kernel
def t18869 : CertTree := (.dual 10001 [(1667,p 0x2e5a924c941c79a58841842082102),(833,p 0xb96a49325071e6922106),(2500,p 0x1a294a),(833,p 0x294a)] [])
theorem t18869_ok : checkTreeNode 12 85 8 [2,1,7,0,0,0,5,0,4,0,6] [] [] t18869 = true := by
  decide +kernel
def t18868 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t18868_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,5,0,4,0,6] [7] [] t18868 = true := by
  decide +kernel
def t18867 : CertTree := (.branch false t37468 [(2,t37469),(3,t37470),(4,t37471),(6,t37472),(7,t37473)])
theorem t18867_ok : checkTreeNode 12 85 8 [2,1,0,0,0,5,0,0,4,7,6] [] [] t18867 = true := by
  dsimp only [t18867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37468_ok,t37469_ok,t37470_ok,t37471_ok,t37472_ok,t37473_ok]
  decide +kernel
def t18866 : CertTree := (.dual 10001 [(526,p 0x2e5a922d482649cc3cd2c418820c2),(527,p 0x2e5a922d482641cc3cd2c418820c2),(526,p 0x2e5a922d482641cc3cd24418818c2),(526,p 0xa528294a)] [])
theorem t18866_ok : checkTreeNode 12 85 8 [2,1,0,0,0,5,0,7,4,0,6] [] [] t18866 = true := by
  decide +kernel
def t18865 : CertTree := (.dual 33 [(1,p 0x2e5a925cb41c520c4cf34618830c2),(3,p 0x2e5a9254941c420c3cd24418820c2),(1,p 0x5cb5244a103cb1c318818c2)] [])
theorem t18865_ok : checkTreeNode 12 85 8 [2,1,0,0,0,5,7,0,4,0,6] [] [] t18865 = true := by
  decide +kernel
def t18864 : CertTree := (.dual 10003 [(233,p 0x2e5a925d728e612728f34618830c2),(232,p 0x2e5a925d728e612728f34618828c2),(233,p 0x2e5a925d524e612728f34618828c2),(697,p 0x172d492678e730b1c318818c2)] [])
theorem t18864_ok : checkTreeNode 12 85 8 [2,1,0,0,7,5,0,0,4,0,6] [] [] t18864 = true := by
  decide +kernel
def t18863 : CertTree := (.dual 84 [(1,p 0x2e5a925d72ce626414834618830c2),(3,p 0x2e5a925d528e622394834618830c2),(6,p 0x2e5a9255320e61e314824418820c2)] [])
theorem t18863_ok : checkTreeNode 12 85 8 [2,1,0,7,0,5,0,0,4,0,6] [] [] t18863 = true := by
  decide +kernel
def t18862 : CertTree := (.dual 10002 [(118,p 0x2e5a925d728e62678c41862083102),(60,p 0x2e5a925d324e62278c41862083102),(118,p 0x2e5a925d324e61e68a41842082102),(769,p 0x2e5a925d320e61e68a41842082102),(118,p 0x2e5a9255320e61e58841842082102),(888,p 0x2e529244f1ce61a2108)] [])
theorem t18862_ok : checkTreeNode 12 85 8 [2,1,7,0,0,5,0,0,4,0,6] [] [] t18862 = true := by
  decide +kernel
def t18861 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t18861_ok : checkTreeNode 12 85 8 [2,1,0,0,0,5,0,0,4,0,6] [7] [] t18861 = true := by
  decide +kernel
def t18860 : CertTree := (.branch false t37462 [(2,t37463),(3,t37464),(5,t37465),(6,t37466),(7,t37467)])
theorem t18860_ok : checkTreeNode 12 85 8 [2,1,0,0,5,0,0,0,4,7,6] [] [] t18860 = true := by
  dsimp only [t18860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37462_ok,t37463_ok,t37464_ok,t37465_ok,t37466_ok,t37467_ok]
  decide +kernel
def t18859 : CertTree := (.dual 10000 [(833,p 0x2e5a922d482a890628d2c518828c2),(417,p 0x2e5a922d482a890628d24418820c2),(1250,p 0xa528318c)] [])
theorem t18859_ok : checkTreeNode 12 85 8 [2,1,0,0,5,0,0,7,4,0,6] [] [] t18859 = true := by
  decide +kernel
def t18858 : CertTree := (.dual 9999 [(833,p 0x2e5a925ca41c990628f2c518828c2),(834,p 0xb96a48942078c628b1c318818c2)] [])
theorem t18858_ok : checkTreeNode 12 85 8 [2,1,0,0,5,0,7,0,4,0,6] [] [] t18858 = true := by
  decide +kernel
def t18857 : CertTree := (.dual 10003 [(233,p 0x2e5a925d728e612728f34618830c2),(232,p 0x2e5a925d728e612728f34618828c2),(233,p 0x2e5a925d524e612728f34618828c2),(697,p 0x172d492678e730b1c318818c2)] [])
theorem t18857_ok : checkTreeNode 12 85 8 [2,1,0,0,5,7,0,0,4,0,6] [] [] t18857 = true := by
  decide +kernel
def t18856 : CertTree := (.dual 10003 [(323,p 0x2e5a925d74c9314418834618830c2),(322,p 0x2e5a925d74c8314398834518828c2),(323,p 0x2e5a925d344731439882c518828c2)] [])
theorem t18856_ok : checkTreeNode 12 85 8 [2,1,0,7,5,0,0,0,4,0,6] [] [] t18856 = true := by
  decide +kernel
def t18855 : CertTree := (.dual 10 [(1,p 0x2e5a9255344731468a41852082902),(1,p 0x16a5113c63182108),(3,p 0xa52889e318c)] [])
theorem t18855_ok : checkTreeNode 12 85 8 [2,1,7,0,5,0,0,0,4,0,6] [] [] t18855 = true := by
  decide +kernel
def t18854 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t18854_ok : checkTreeNode 12 85 8 [2,1,0,0,5,0,0,0,4,0,6] [7] [] t18854 = true := by
  decide +kernel
def t18825 : CertTree := (.conflictDup 7 9 9 11)
theorem t18825_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,0,4,7,5,6] [] [] t18825 = true := by
  decide +kernel
def t18824 : CertTree := (.conflictDup 6 8 9 11)
theorem t18824_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,7,4,0,5,6] [] [] t18824 = true := by
  decide +kernel
def t18823 : CertTree := (.branch false t37408 [(2,t37409),(3,t37410),(4,t37411),(6,t37412),(8,t37413)])
theorem t18823_ok : checkTreeNode 12 85 8 [2,1,0,0,0,7,0,4,0,5,6] [] [] t18823 = true := by
  dsimp only [t18823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37408_ok,t37409_ok,t37410_ok,t37411_ok,t37412_ok,t37413_ok]
  decide +kernel
def t18822 : CertTree := (.branch false t37402 [(2,t37403),(3,t37404),(5,t37405),(6,t37406),(8,t37407)])
theorem t18822_ok : checkTreeNode 12 85 8 [2,1,0,0,7,0,0,4,0,5,6] [] [] t18822 = true := by
  dsimp only [t18822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37402_ok,t37403_ok,t37404_ok,t37405_ok,t37406_ok,t37407_ok]
  decide +kernel
def t18821 : CertTree := (.dual 16 [(1,p 0x172d282a9a239482c518828c2),(1,p 0x172d282689e31482c418820c2)] [])
theorem t18821_ok : checkTreeNode 12 85 8 [2,1,0,7,0,0,0,4,0,5,6] [] [] t18821 = true := by
  decide +kernel
def t18820 : CertTree := (.dual 1 [(1,p 0x25291e6962108)] [])
theorem t18820_ok : checkTreeNode 12 85 8 [2,1,7,0,0,0,0,4,0,5,6] [] [] t18820 = true := by
  decide +kernel
def t18819 : CertTree := (.dual 48 [(2,p 0x2e5a505d344f34518828c2),(1,p 0x2e5a504d13cd2c418820c2),(2,p 0x2e5a504513cd24418820c2),(3,p 0x5a5244f34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t18819_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,0,4,0,5,6] [7] [] t18819 = true := by
  decide +kernel
def t8787 : CertTree := (.branch false t18868 [(2,t18869),(3,t18870),(4,t18871),(5,t18872),(7,t18873),(9,t18874)])
theorem t8787_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,5,0,4,0,6] [] [] t8787 = true := by
  dsimp only [t8787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18868_ok,t18869_ok,t18870_ok,t18871_ok,t18872_ok,t18873_ok,t18874_ok]
  decide +kernel
def t8786 : CertTree := (.dual 10000 [(678,p 0xb96b50b5a4b9483933cf2c518828c2),(339,p 0xb96b50b5a4a9483913cd24418820c2),(508,p 0xb96b50b5a4990838f3cb1c318818c2),(170,p 0x5cb5a879648e18c4),(169,p 0xb5ac318c)] [])
theorem t8786_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,5,0,4,6,0] [] [] t8786 = true := by
  decide +kernel
def t8785 : CertTree := (.dual 48 [(2,p 0xbae5a922d4816a39344f34518828c2),(1,p 0x5d72d4916a4113cd2c418820c2),(2,p 0x5d72d4916a4113cd24418820c2),(3,p 0x2eb96a48f34b1c318818c2),(1,p 0x5cb5286962108),(15,p 0x5ad6)] [])
theorem t8785_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,5,6,4,0,0] [] [] t8785 = true := by
  decide +kernel
def t8784 : CertTree := (.dual 10003 [(278,p 0xbae5a925cb41c5a0c5513c718838c2),(694,p 0xbae5a9254941c4a0c3cd24418820c2),(139,p 0x5d72d4926420e3cd24418820c2),(278,p 0x175ca52442103491c318818c2),(2083,p 0x2e5294)] [])
theorem t8784_ok : checkTreeNode 12 85 7 [2,1,0,0,0,6,5,0,4,0,0] [] [] t8784 = true := by
  decide +kernel
def t8783 : CertTree := (.dual 13 [(1,p 0xbae5a925cb41c990628f34518828c2),(1,p 0xbae5a9244841c78c628b1c318818c2)] [])
theorem t8783_ok : checkTreeNode 12 85 7 [2,1,0,0,6,0,5,0,4,0,0] [] [] t8783 = true := by
  decide +kernel
def t8782 : CertTree := (.dual 8 [(1,p 0xbae5a925ca41c89e39482c518820c2),(1,p 0x5ca528318c),(3,p 0x5ad6)] [])
theorem t8782_ok : checkTreeNode 12 85 7 [2,1,0,6,0,0,5,0,4,0,0] [] [] t8782 = true := by
  decide +kernel
def t8781 : CertTree := (.dual 48 [(2,p 0xbae5a925cb41c9a278c41852082902),(1,p 0xbae5a925c941c89e68a41842082102),(2,p 0xbae5a925c841c89e68841842082102),(3,p 0xbae5a9244841c79a2908),(1,p 0xb96a5084206962108),(15,p 0x5ad6)] [])
theorem t8781_ok : checkTreeNode 12 85 7 [2,1,6,0,0,0,5,0,4,0,0] [] [] t8781 = true := by
  decide +kernel
def t8780 : CertTree := (.dual 48 [(2,p 0x175cb524b96839344f34518828c2),(1,p 0x175cb524b9283913cd2c418820c2),(2,p 0x175cb524b9083913cd24418820c2),(3,p 0x175cb524890838f34b1c318818c2),(1,p 0xb96a5084206962108),(15,p 0x5ad6)] [])
theorem t8780_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,5,0,4,0,0] [6] [] t8780 = true := by
  decide +kernel
def t8779 : CertTree := (.branch false t18861 [(2,t18862),(3,t18863),(4,t18864),(6,t18865),(7,t18866),(9,t18867)])
theorem t8779_ok : checkTreeNode 12 85 7 [2,1,0,0,0,5,0,0,4,0,6] [] [] t8779 = true := by
  dsimp only [t8779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18861_ok,t18862_ok,t18863_ok,t18864_ok,t18865_ok,t18866_ok,t18867_ok]
  decide +kernel
def t8778 : CertTree := (.dual 9997 [(444,p 0xb96b50b5a4bae51cc4cf34618830c2),(223,p 0xb96b50b5a4ba641cc3cd24418820c2),(222,p 0xb96b50b5a4aa641cc3cd24418820c2),(222,p 0xb96b50b5a4aa241cc3cd24418820c2),(222,p 0xb96b50b5a489e39cc3491c318818c2)] [])
theorem t8778_ok : checkTreeNode 12 85 7 [2,1,0,0,0,5,0,0,4,6,0] [] [] t8778 = true := by
  decide +kernel
def t8777 : CertTree := (.dual 48 [(2,p 0xbae5a922d482e49cc44f34518828c2),(1,p 0xbae5a922d482641cc3cd2c418820c2),(2,p 0xbae5a922d482241cc3cd24418820c2),(3,p 0x5d72d492239cc34b1c318818c2),(1,p 0x2e5a941ce7162108),(15,p 0x5ad6)] [])
theorem t8777_ok : checkTreeNode 12 85 7 [2,1,0,0,0,5,0,6,4,0,0] [] [] t8777 = true := by
  decide +kernel
def t8776 : CertTree := (.dual 10003 [(278,p 0xbae5a925cb41c5a0c5513c718838c2),(694,p 0xbae5a9254941c4a0c3cd24418820c2),(139,p 0x5d72d4926420e3cd24418820c2),(278,p 0x175ca52442103491c318818c2),(2083,p 0x2e5294)] [])
theorem t8776_ok : checkTreeNode 12 85 7 [2,1,0,0,0,5,6,0,4,0,0] [] [] t8776 = true := by
  decide +kernel
def t8775 : CertTree := (.dual 10003 [(370,p 0xbae5a925d72ce614728f34618830c2),(371,p 0xbae5a925d524e610728f34618830c2),(370,p 0x5d72d492678e73091c318818c2),(1852,p 0x2e5294)] [])
theorem t8775_ok : checkTreeNode 12 85 7 [2,1,0,0,6,5,0,0,4,0,0] [] [] t8775 = true := by
  decide +kernel
def t8774 : CertTree := (.dual 8 [(1,p 0xbae5a925d520e61e39482c518820c2),(1,p 0x2e5294),(3,p 0x5ad6)] [])
theorem t8774_ok : checkTreeNode 12 85 7 [2,1,0,6,0,5,0,0,4,0,0] [] [] t8774 = true := by
  decide +kernel
def t8773 : CertTree := (.dual 48 [(2,p 0xbae5a925d724e62278c41852082902),(1,p 0xbae5a925d320e61e68a41842082102),(2,p 0xbae5a925d120e61e68841842082102),(3,p 0xbae5a924511ce61a2908),(1,p 0xb96a5111ce7162108),(15,p 0x5ad6)] [])
theorem t8773_ok : checkTreeNode 12 85 7 [2,1,6,0,0,5,0,0,4,0,0] [] [] t8773 = true := by
  decide +kernel
def t8772 : CertTree := (.dual 48 [(2,p 0x175cb524bae49cc44f34518828c2),(1,p 0x175cb524ba641cc3cd2c418820c2),(2,p 0x175cb524ba241cc3cd24418820c2),(3,p 0x175cb5248a239cc34b1c318818c2),(1,p 0xb96a5111ce7162108),(15,p 0x5ad6)] [])
theorem t8772_ok : checkTreeNode 12 85 7 [2,1,0,0,0,5,0,0,4,0,0] [6] [] t8772 = true := by
  decide +kernel
def t8771 : CertTree := (.branch false t18854 [(2,t18855),(3,t18856),(5,t18857),(6,t18858),(7,t18859),(9,t18860)])
theorem t8771_ok : checkTreeNode 12 85 7 [2,1,0,0,5,0,0,0,4,0,6] [] [] t8771 = true := by
  dsimp only [t8771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18854_ok,t18855_ok,t18856_ok,t18857_ok,t18858_ok,t18859_ok,t18860_ok]
  decide +kernel
def t8770 : CertTree := (.dual 9996 [(256,p 0xb96b50b5a4baea92628f34618830c2),(513,p 0xb96b50b5a4baa890628f2c518828c2),(513,p 0xb96b50b5a49a278c628b1c318818c2),(256,p 0xb96b50b5a499e78c628b1c318818c2)] [])
theorem t8770_ok : checkTreeNode 12 85 7 [2,1,0,0,5,0,0,0,4,6,0] [] [] t8770 = true := by
  decide +kernel
def t8769 : CertTree := (.dual 48 [(2,p 0xbae5a922d482e990628f34518828c2),(1,p 0xbae5a922d482688e628d2c418820c2),(2,p 0xbae5a922d482288e628d24418820c2),(3,p 0x5d72d492278c628b1c318818c2),(1,p 0x2e5a943c63182108),(15,p 0x5ad6)] [])
theorem t8769_ok : checkTreeNode 12 85 7 [2,1,0,0,5,0,0,6,4,0,0] [] [] t8769 = true := by
  decide +kernel
def t8768 : CertTree := (.dual 13 [(1,p 0xbae5a925cb41c990628f34518828c2),(1,p 0xbae5a9244841c78c628b1c318818c2)] [])
theorem t8768_ok : checkTreeNode 12 85 7 [2,1,0,0,5,0,6,0,4,0,0] [] [] t8768 = true := by
  decide +kernel
def t8767 : CertTree := (.dual 10003 [(370,p 0xbae5a925d72ce614728f34618830c2),(371,p 0xbae5a925d524e610728f34618830c2),(370,p 0x5d72d492678e73091c318818c2),(1852,p 0x2e5294)] [])
theorem t8767_ok : checkTreeNode 12 85 7 [2,1,0,0,5,6,0,0,4,0,0] [] [] t8767 = true := by
  decide +kernel
def t8766 : CertTree := (.dual 8 [(1,p 0xbae5a925d544731439882c518820c2),(1,p 0x5ca528318c),(3,p 0x5ad6)] [])
theorem t8766_ok : checkTreeNode 12 85 7 [2,1,0,6,5,0,0,0,4,0,0] [] [] t8766 = true := by
  decide +kernel
def t8765 : CertTree := (.dual 48 [(2,p 0xbae5a925d74c831478c41852082902),(1,p 0xbae5a925d344731468a41842082102),(2,p 0xbae5a925d144731468841842082102),(3,p 0xbae5a924513c63142908),(1,p 0xb96a5113c63182108),(15,p 0x5ad6)] [])
theorem t8765_ok : checkTreeNode 12 85 7 [2,1,6,0,5,0,0,0,4,0,0] [] [] t8765 = true := by
  decide +kernel
def t8764 : CertTree := (.dual 48 [(2,p 0x175cb524bae990628f34518828c2),(1,p 0x175cb524ba688e628d2c418820c2),(2,p 0x175cb524ba288e628d24418820c2),(3,p 0x175cb5248a278c628b1c318818c2),(1,p 0xb96a5113c63182108),(15,p 0x5ad6)] [])
theorem t8764_ok : checkTreeNode 12 85 7 [2,1,0,0,5,0,0,0,4,0,0] [6] [] t8764 = true := by
  decide +kernel
def t8755 : CertTree := (.branch false t18819 [(2,t18820),(3,t18821),(4,t18822),(5,t18823),(6,t18824),(8,t18825)])
theorem t8755_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,0,4,0,5,6] [] [] t8755 = true := by
  dsimp only [t8755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18819_ok,t18820_ok,t18821_ok,t18822_ok,t18823_ok,t18824_ok,t18825_ok]
  decide +kernel
def t8754 : CertTree := (.dual 48 [(2,p 0xb96b50b5a45ad05d344f34518828c2),(1,p 0xb96b50b5a45ad04d13cd2c418820c2),(2,p 0xb96b50b5a45ad04513cd24418820c2),(3,p 0x5cb5a85ad244f34b1c318818c2),(1,p 0x172d6a1e6962108),(15,p 0x5ad6)] [])
theorem t8754_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,0,4,6,5,0] [] [] t8754 = true := by
  decide +kernel
def t8753 : CertTree := (.dual 8 [(1,p 0xb96b5172d2814939144d2c418820c2),(1,p 0x172d6a1a59218c6)] [])
theorem t8753_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,6,4,0,5,0] [] [] t8753 = true := by
  decide +kernel
def t8752 : CertTree := (.dual 10003 [(455,p 0xb96b5172d282a41cc44d2c518820c2),(454,p 0xb96b5172d282641cc44d2c518820c2),(455,p 0xb96b5172d282641cc44d24418820c2),(454,p 0x2e5ad4),(3637,p 0x5ad6)] [])
theorem t8752_ok : checkTreeNode 12 85 7 [2,1,0,0,0,6,0,4,0,5,0] [] [] t8752 = true := by
  decide +kernel
def t8751 : CertTree := (.dual 16 [(1,p 0xb96b5172d282a890628d2c518828c2),(1,p 0xb96b5172d282a890628d2c418820c2),(2,p 0xb5ac318c)] [])
theorem t8751_ok : checkTreeNode 12 85 7 [2,1,0,0,6,0,0,4,0,5,0] [] [] t8751 = true := by
  decide +kernel
def t8750 : CertTree := (.dual 50 [(1,p 0xb96b5172d282eaa2414834618830c2),(1,p 0xb96b5172d282eaa2414834518828c2),(4,p 0xb96b5172d282689e31482c418820c2)] [])
theorem t8750_ok : checkTreeNode 12 85 7 [2,1,0,6,0,0,0,4,0,5,0] [] [] t8750 = true := by
  decide +kernel
def t8749 : CertTree := (.dual 10002 [(208,p 0xb96b5172d282a8a268a41842082102),(834,p 0xb96b5172d282689e68a41842082102),(625,p 0xb96b51529282269a2108),(2083,p 0x172d6a1e6962108),(208,p 0x172d6a1a294a)] [])
theorem t8749_ok : checkTreeNode 12 85 7 [2,1,6,0,0,0,0,4,0,5,0] [] [] t8749 = true := by
  decide +kernel
def t8748 : CertTree := (.dual 48 [(2,p 0x172d6a2e5a505d344f34518828c2),(1,p 0x172d6a2e5a504d13cd2c418820c2),(2,p 0x172d6a2e5a504513cd24418820c2),(3,p 0x5cb5a85a5244f34b1c318818c2),(1,p 0x172d6a1e6962108),(15,p 0x5ad6)] [])
theorem t8748_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,0,4,0,5,0] [6] [] t8748 = true := by
  decide +kernel
def t3299 : CertTree := (.dual 48 [(2,p 0x2e5ad45d75d344f34518828c2),(1,p 0x2e5ad45d74d13cd2c418820c2),(2,p 0x2e5ad45d74513cd24418820c2),(3,p 0x2e5ad45d144f34b1c318818c2),(1,p 0x5cb5a889e6962108),(15,p 0x5ad6)] [])
theorem t3299_ok : checkTreeNode 12 85 6 [2,1,0,0,0,0,0,0,0,4,0] [5] [] t3299 = true := by
  decide +kernel
def t3297 : CertTree := (.dual 10000 [(98,p 0x172d6a16b4975d33cf2c518828c2),(98,p 0x172d6a16b4975513cd24418820c2),(882,p 0x172d6a16b4974cf3cd24418820c2),(393,p 0x172d6a16b49544f34b1c318818c2),(686,p 0x172d6a16b4933cf34b1c318818c2),(980,p 0x172d6a1e6962108),(392,p 0xb5ac39ce)] [])
theorem t3297_ok : checkTreeNode 12 85 6 [2,1,0,0,0,0,0,0,4,5,0] [] [] t3297 = true := by
  decide +kernel
def t3296 : CertTree := (.dual 10000 [(833,p 0x175cb5245a9055144d2c518828c2),(417,p 0x175cb5245a9055144d24418820c2),(1250,p 0x5ca528318c),(3750,p 0x5ad6)] [])
theorem t3296_ok : checkTreeNode 12 85 6 [2,1,0,0,0,0,0,5,4,0,0] [] [] t3296 = true := by
  decide +kernel
def t3295 : CertTree := (.branch false t8780 [(2,t8781),(3,t8782),(4,t8783),(5,t8784),(7,t8785),(9,t8786),(10,t8787)])
theorem t3295_ok : checkTreeNode 12 85 6 [2,1,0,0,0,0,5,0,4,0,0] [] [] t3295 = true := by
  dsimp only [t3295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8780_ok,t8781_ok,t8782_ok,t8783_ok,t8784_ok,t8785_ok,t8786_ok,t8787_ok]
  decide +kernel
def t3294 : CertTree := (.branch false t8772 [(2,t8773),(3,t8774),(4,t8775),(6,t8776),(7,t8777),(9,t8778),(10,t8779)])
theorem t3294_ok : checkTreeNode 12 85 6 [2,1,0,0,0,5,0,0,4,0,0] [] [] t3294 = true := by
  dsimp only [t3294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8772_ok,t8773_ok,t8774_ok,t8775_ok,t8776_ok,t8777_ok,t8778_ok,t8779_ok]
  decide +kernel
def t3293 : CertTree := (.branch false t8764 [(2,t8765),(3,t8766),(5,t8767),(6,t8768),(7,t8769),(9,t8770),(10,t8771)])
theorem t3293_ok : checkTreeNode 12 85 6 [2,1,0,0,5,0,0,0,4,0,0] [] [] t3293 = true := by
  dsimp only [t3293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8764_ok,t8765_ok,t8766_ok,t8767_ok,t8768_ok,t8769_ok,t8770_ok,t8771_ok]
  decide +kernel
def t3292 : CertTree := (.dual 8 [(1,p 0x175cb524baa89e39482c518820c2),(1,p 0x5ca528318c),(3,p 0x5ad6)] [])
theorem t3292_ok : checkTreeNode 12 85 6 [2,1,0,5,0,0,0,0,4,0,0] [] [] t3292 = true := by
  decide +kernel
def t3291 : CertTree := (.dual 10001 [(417,p 0x175cb524bae9a278c41852082902),(416,p 0x175cb524ba689e68a41842082102),(417,p 0x175cb5249a279e58841842082102),(417,p 0x175cb52499e79a2108),(416,p 0x5d529492279a294a)] [])
theorem t3291_ok : checkTreeNode 12 85 6 [2,1,5,0,0,0,0,0,4,0,0] [] [] t3291 = true := by
  decide +kernel
def t3290 : CertTree := (.dual 48 [(2,p 0x2eb96a4975d344f34518828c2),(1,p 0x2eb96a4974d13cd2c418820c2),(2,p 0x2eb96a4974513cd24418820c2),(3,p 0x2eb96a49144f34b1c318818c2),(1,p 0x5cb52889e6962108),(15,p 0x5ad6)] [])
theorem t3290_ok : checkTreeNode 12 85 6 [2,1,0,0,0,0,0,0,4,0,0] [5] [] t3290 = true := by
  decide +kernel
def t3288 : CertTree := (.branch false t8748 [(2,t8749),(3,t8750),(4,t8751),(5,t8752),(6,t8753),(8,t8754),(10,t8755)])
theorem t3288_ok : checkTreeNode 12 85 6 [2,1,0,0,0,0,0,4,0,5,0] [] [] t3288 = true := by
  dsimp only [t3288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8748_ok,t8749_ok,t8750_ok,t8751_ok,t8752_ok,t8753_ok,t8754_ok,t8755_ok]
  decide +kernel
end Pure12L85
