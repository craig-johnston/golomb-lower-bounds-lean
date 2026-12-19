import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208498 : CertTree := (.conflictDup 5 8 8 11)
theorem t208498_ok : checkTreeNode 12 85 16 [1,9,4,0,5,2,15,6,12,8,3] [] [] t208498 = true := by
  decide +kernel
def t208497 : CertTree := (.conflictDup 3 5 8 10)
theorem t208497_ok : checkTreeNode 12 85 16 [1,9,4,15,5,2,0,6,12,8,3] [] [] t208497 = true := by
  decide +kernel
def t208496 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t208496_ok : checkTreeNode 12 85 16 [1,9,4,0,5,2,0,6,12,8,3] [15] [] t208496 = true := by
  decide +kernel
def t202435 : CertTree := (.branch false t208496 [(3,t208497),(6,t208498)])
theorem t202435_ok : checkTreeNode 12 85 15 [1,9,4,0,5,2,0,6,12,8,3] [] [] t202435 = true := by
  dsimp only [t202435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208496_ok,t208497_ok,t208498_ok]
  decide +kernel
def t188732 : CertTree := (.conflictDup 6 8 8 11)
theorem t188732_ok : checkTreeNode 12 85 14 [1,10,4,0,5,2,13,8,12,6,3] [] [] t188732 = true := by
  decide +kernel
def t188731 : CertTree := (.conflictDup 3 5 8 10)
theorem t188731_ok : checkTreeNode 12 85 14 [1,10,4,13,5,2,0,8,12,6,3] [] [] t188731 = true := by
  decide +kernel
def t188730 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t188730_ok : checkTreeNode 12 85 14 [1,10,4,0,5,2,0,8,12,6,3] [13] [] t188730 = true := by
  decide +kernel
def t188729 : CertTree := (.advance 0 3 t202435)
theorem t188729_ok : checkTreeNode 12 85 14 [1,9,4,0,5,2,0,6,12,8,3] [] [] t188729 = true := by
  dsimp only [t188729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202435_ok]
  decide +kernel
def t161924 : CertTree := (.branch false t188730 [(3,t188731),(6,t188732)])
theorem t161924_ok : checkTreeNode 12 85 13 [1,10,4,0,5,2,0,8,12,6,3] [] [] t161924 = true := by
  dsimp only [t161924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188730_ok,t188731_ok,t188732_ok]
  decide +kernel
def t161923 : CertTree := (.conflictDup 1 3 5 7)
theorem t161923_ok : checkTreeNode 12 85 13 [1,10,4,0,5,2,12,8,0,6,3] [] [] t161923 = true := by
  decide +kernel
def t161922 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t161922_ok : checkTreeNode 12 85 13 [1,10,4,12,5,2,0,8,0,6,3] [] [] t161922 = true := by
  decide +kernel
def t161921 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161921_ok : checkTreeNode 12 85 13 [1,10,4,0,5,2,0,8,0,6,3] [12] [] t161921 = true := by
  decide +kernel
def t161920 : CertTree := (.advance 1 3 t188729)
theorem t161920_ok : checkTreeNode 12 85 13 [1,9,4,0,5,2,0,6,12,8,3] [] [] t161920 = true := by
  dsimp only [t161920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188729_ok]
  decide +kernel
def t161919 : CertTree := (.conflictDup 0 3 5 7)
theorem t161919_ok : checkTreeNode 12 85 13 [1,9,4,0,5,2,12,6,0,8,3] [] [] t161919 = true := by
  decide +kernel
def t161918 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t161918_ok : checkTreeNode 12 85 13 [1,9,4,12,5,2,0,6,0,8,3] [] [] t161918 = true := by
  decide +kernel
def t161917 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t161917_ok : checkTreeNode 12 85 13 [1,9,4,0,5,2,0,6,0,8,3] [12] [] t161917 = true := by
  decide +kernel
def t123877 : CertTree := (.conflictDup 6 8 8 10)
theorem t123877_ok : checkTreeNode 12 85 12 [1,0,4,8,0,2,5,11,10,6,3] [] [] t123877 = true := by
  decide +kernel
def t123876 : CertTree := (.conflictDup 3 5 8 11)
theorem t123876_ok : checkTreeNode 12 85 12 [1,0,4,8,11,2,5,0,10,6,3] [] [] t123876 = true := by
  decide +kernel
def t123875 : CertTree := (.conflictDup 0 3 8 10)
theorem t123875_ok : checkTreeNode 12 85 12 [1,11,4,8,0,2,5,0,10,6,3] [] [] t123875 = true := by
  decide +kernel
def t123874 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t123874_ok : checkTreeNode 12 85 12 [1,0,4,8,0,2,5,0,10,6,3] [11] [] t123874 = true := by
  decide +kernel
def t123873 : CertTree := (.branch false t161921 [(3,t161922),(6,t161923),(8,t161924)])
theorem t123873_ok : checkTreeNode 12 85 12 [1,10,4,0,5,2,0,8,0,6,3] [] [] t123873 = true := by
  dsimp only [t123873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161921_ok,t161922_ok,t161923_ok,t161924_ok]
  decide +kernel
def t123872 : CertTree := (.branch false t161917 [(3,t161918),(6,t161919),(8,t161920)])
theorem t123872_ok : checkTreeNode 12 85 12 [1,9,4,0,5,2,0,6,0,8,3] [] [] t123872 = true := by
  dsimp only [t123872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161917_ok,t161918_ok,t161919_ok,t161920_ok]
  decide +kernel
def t123569 : CertTree := (.dual 4 [(1,p 0x111ce61a314824318818c2)] [])
theorem t123569_ok : checkTreeNode 12 85 12 [1,9,0,6,0,2,0,11,5,3,4] [] [] t123569 = true := by
  decide +kernel
def t123568 : CertTree := (.dual 2 [(1,p 0x10840629418c6),(1,p 0x842018c6)] [])
theorem t123568_ok : checkTreeNode 12 85 12 [1,9,0,6,0,2,11,0,5,3,4] [] [] t123568 = true := by
  decide +kernel
def t123567 : CertTree := (.dual 5 [(1,p 0xa9e39cc24318818c2),(1,p 0x113c739818c6),(1,p 0x2239ce)] [])
theorem t123567_ok : checkTreeNode 12 85 12 [1,9,0,6,11,2,0,0,5,3,4] [] [] t123567 = true := by
  decide +kernel
def t123566 : CertTree := (.dual 9 [(1,p 0x5d120e61e3148),(1,p 0x54f1ce61a3148),(2,p 0x39ce)] [])
theorem t123566_ok : checkTreeNode 12 85 12 [1,9,11,6,0,2,0,0,5,3,4] [] [] t123566 = true := by
  decide +kernel
def t123565 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t123565_ok : checkTreeNode 12 85 12 [1,9,0,6,0,2,0,0,5,3,4] [11] [] t123565 = true := by
  decide +kernel
def t86808 : CertTree := (.dual 8 [(1,p 0x1120e61a68841842082102),(2,p 0xf1ce61a2108)] [])
theorem t86808_ok : checkTreeNode 12 85 11 [1,7,4,0,0,2,0,5,10,6,3] [] [] t86808 = true := by
  decide +kernel
def t86807 : CertTree := (.conflictDup 0 3 5 7)
theorem t86807_ok : checkTreeNode 12 85 11 [1,7,4,0,0,2,10,5,0,6,3] [] [] t86807 = true := by
  decide +kernel
def t86806 : CertTree := (.conflictDup 0 3 4 6)
theorem t86806_ok : checkTreeNode 12 85 11 [1,7,4,0,10,2,0,5,0,6,3] [] [] t86806 = true := by
  decide +kernel
def t86805 : CertTree := (.dual 10001 [(588,p 0x172d282241cc3c62903146),(1177,p 0xb94941120e61a3148),(588,p 0x4a52448398314a)] [])
theorem t86805_ok : checkTreeNode 12 85 11 [1,7,4,10,0,2,0,5,0,6,3] [] [] t86805 = true := by
  decide +kernel
def t86804 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t86804_ok : checkTreeNode 12 85 11 [1,7,4,0,0,2,0,5,0,6,3] [10] [] t86804 = true := by
  decide +kernel
def t86803 : CertTree := (.conflictDup 5 8 8 11)
theorem t86803_ok : checkTreeNode 12 85 11 [1,0,4,0,0,2,5,10,8,6,3] [] [] t86803 = true := by
  decide +kernel
def t86802 : CertTree := (.conflictDup 4 7 8 11)
theorem t86802_ok : checkTreeNode 12 85 11 [1,0,4,0,10,2,5,0,8,6,3] [] [] t86802 = true := by
  decide +kernel
def t86801 : CertTree := (.conflictDup 2 4 8 10)
theorem t86801_ok : checkTreeNode 12 85 11 [1,0,4,10,0,2,5,0,8,6,3] [] [] t86801 = true := by
  decide +kernel
def t86800 : CertTree := (.conflictDup 1 3 8 10)
theorem t86800_ok : checkTreeNode 12 85 11 [1,10,4,0,0,2,5,0,8,6,3] [] [] t86800 = true := by
  decide +kernel
def t86799 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t86799_ok : checkTreeNode 12 85 11 [1,0,4,0,0,2,5,0,8,6,3] [10] [] t86799 = true := by
  decide +kernel
def t86798 : CertTree := (.branch false t123874 [(1,t123875),(4,t123876),(7,t123877)])
theorem t86798_ok : checkTreeNode 12 85 11 [1,0,4,8,0,2,5,0,10,6,3] [] [] t86798 = true := by
  dsimp only [t86798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123874_ok,t123875_ok,t123876_ok,t123877_ok]
  decide +kernel
def t86797 : CertTree := (.dual 10000 [(312,p 0x5cb4a05a4e2d262241481ca31a3082),(313,p 0x5cb4a05a4e2d2622394818a3122082),(1250,p 0x525218a50e1882)] [])
theorem t86797_ok : checkTreeNode 12 85 11 [1,0,4,8,0,2,5,10,0,6,3] [] [] t86797 = true := by
  decide +kernel
def t86796 : CertTree := (.conflictDup 2 4 4 6)
theorem t86796_ok : checkTreeNode 12 85 11 [1,0,4,8,10,2,5,0,0,6,3] [] [] t86796 = true := by
  decide +kernel
def t86795 : CertTree := (.dual 4 [(1,p 0xba2420e21061a3148),(1,p 0x264210)] [])
theorem t86795_ok : checkTreeNode 12 85 11 [1,10,4,8,0,2,5,0,0,6,3] [] [] t86795 = true := by
  decide +kernel
def t86794 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t86794_ok : checkTreeNode 12 85 11 [1,0,4,8,0,2,5,0,0,6,3] [10] [] t86794 = true := by
  decide +kernel
def t86793 : CertTree := (.dual 10000 [(122,p 0x172ce614728f1c831a3082),(1219,p 0x1120e60e728d18830e1882),(976,p 0x1e39cc10840e1882)] [])
theorem t86793_ok : checkTreeNode 12 85 11 [1,0,4,0,5,2,0,10,8,6,3] [] [] t86793 = true := by
  decide +kernel
def t86792 : CertTree := (.conflictDup 4 7 8 11)
theorem t86792_ok : checkTreeNode 12 85 11 [1,0,4,0,5,2,10,0,8,6,3] [] [] t86792 = true := by
  decide +kernel
def t86791 : CertTree := (.conflictDup 3 6 8 11)
theorem t86791_ok : checkTreeNode 12 85 11 [1,0,4,10,5,2,0,0,8,6,3] [] [] t86791 = true := by
  decide +kernel
def t86790 : CertTree := (.conflictDup 1 3 8 10)
theorem t86790_ok : checkTreeNode 12 85 11 [1,10,4,0,5,2,0,0,8,6,3] [] [] t86790 = true := by
  decide +kernel
def t86789 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t86789_ok : checkTreeNode 12 85 11 [1,0,4,0,5,2,0,0,8,6,3] [10] [] t86789 = true := by
  decide +kernel
def t86788 : CertTree := (.dual 6 [(1,p 0x1120e610728d18830e1882)] [])
theorem t86788_ok : checkTreeNode 12 85 11 [1,0,4,0,5,2,0,8,10,6,3] [] [] t86788 = true := by
  decide +kernel
def t86787 : CertTree := (.dual 21 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb96940d14830e1882)] [])
theorem t86787_ok : checkTreeNode 12 85 11 [1,0,4,0,5,2,10,8,0,6,3] [] [] t86787 = true := by
  decide +kernel
def t86786 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t86786_ok : checkTreeNode 12 85 11 [1,0,4,10,5,2,0,8,0,6,3] [] [] t86786 = true := by
  decide +kernel
def t86785 : CertTree := (.advance 0 2 t123873)
theorem t86785_ok : checkTreeNode 12 85 11 [1,10,4,0,5,2,0,8,0,6,3] [] [] t86785 = true := by
  dsimp only [t86785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123873_ok]
  decide +kernel
def t86784 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t86784_ok : checkTreeNode 12 85 11 [1,0,4,0,5,2,0,8,0,6,3] [10] [] t86784 = true := by
  decide +kernel
def t86783 : CertTree := (.advance 9 11 t123872)
theorem t86783_ok : checkTreeNode 12 85 11 [1,9,4,0,5,2,0,6,0,8,3] [] [] t86783 = true := by
  dsimp only [t86783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123872_ok]
  decide +kernel
def t86507 : CertTree := (.branch false t123565 [(2,t123566),(4,t123567),(6,t123568),(7,t123569)])
theorem t86507_ok : checkTreeNode 12 85 11 [1,9,0,6,0,2,0,0,5,3,4] [] [] t86507 = true := by
  dsimp only [t86507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123565_ok,t123566_ok,t123567_ok,t123568_ok,t123569_ok]
  decide +kernel
def t50868 : CertTree := (.branch false t86804 [(3,t86805),(4,t86806),(6,t86807),(8,t86808)])
theorem t50868_ok : checkTreeNode 12 85 10 [1,7,4,0,0,2,0,5,0,6,3] [] [] t50868 = true := by
  dsimp only [t50868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86804_ok,t86805_ok,t86806_ok,t86807_ok,t86808_ok]
  decide +kernel
def t50867 : CertTree := (.dual 8 [(1,p 0x1324e610728d1883122082),(1,p 0xa1082)] [])
theorem t50867_ok : checkTreeNode 12 85 10 [1,0,4,0,6,2,0,5,9,7,3] [] [] t50867 = true := by
  decide +kernel
def t50866 : CertTree := (.dual 9998 [(161,p 0x2e5a502d271693111c831a3082),(484,p 0x2e5a502d2714930f1c83122082),(1371,p 0x14948910830e1882)] [])
theorem t50866_ok : checkTreeNode 12 85 10 [1,0,4,0,6,2,9,5,0,7,3] [] [] t50866 = true := by
  decide +kernel
def t50865 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t50865_ok : checkTreeNode 12 85 10 [1,0,4,9,6,2,0,5,0,7,3] [] [] t50865 = true := by
  decide +kernel
def t50864 : CertTree := (.conflictDup 0 2 9 11)
theorem t50864_ok : checkTreeNode 12 85 10 [1,9,4,0,6,2,0,5,0,7,3] [] [] t50864 = true := by
  decide +kernel
def t50863 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t50863_ok : checkTreeNode 12 85 10 [1,0,4,0,6,2,0,5,0,7,3] [9] [] t50863 = true := by
  decide +kernel
def t50862 : CertTree := (.branch false t86799 [(1,t86800),(3,t86801),(4,t86802),(7,t86803)])
theorem t50862_ok : checkTreeNode 12 85 10 [1,0,4,0,0,2,5,0,8,6,3] [] [] t50862 = true := by
  dsimp only [t50862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86799_ok,t86800_ok,t86801_ok,t86802_ok,t86803_ok]
  decide +kernel
def t50861 : CertTree := (.branch false t86794 [(1,t86795),(4,t86796),(7,t86797),(8,t86798)])
theorem t50861_ok : checkTreeNode 12 85 10 [1,0,4,8,0,2,5,0,0,6,3] [] [] t50861 = true := by
  dsimp only [t50861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86794_ok,t86795_ok,t86796_ok,t86797_ok,t86798_ok]
  decide +kernel
def t50860 : CertTree := (.branch false t86789 [(1,t86790),(3,t86791),(6,t86792),(7,t86793)])
theorem t50860_ok : checkTreeNode 12 85 10 [1,0,4,0,5,2,0,0,8,6,3] [] [] t50860 = true := by
  dsimp only [t50860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86789_ok,t86790_ok,t86791_ok,t86792_ok,t86793_ok]
  decide +kernel
def t50859 : CertTree := (.branch false t86784 [(1,t86785),(3,t86786),(6,t86787),(8,t86788)])
theorem t50859_ok : checkTreeNode 12 85 10 [1,0,4,0,5,2,0,8,0,6,3] [] [] t50859 = true := by
  dsimp only [t50859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86784_ok,t86785_ok,t86786_ok,t86787_ok,t86788_ok]
  decide +kernel
def t50858 : CertTree := (.dual 5000 [(64,p 0x172ce614728f1c831a3082),(577,p 0x1120e60e728d18830e1882),(64,p 0xf1ce60e728b10830e1882),(449,p 0x1e39cc10840e1882)] [])
theorem t50858_ok : checkTreeNode 12 85 10 [1,0,4,0,5,2,0,9,6,8,3] [] [] t50858 = true := by
  decide +kernel
def t50857 : CertTree := (.conflictDup 5 7 9 11)
theorem t50857_ok : checkTreeNode 12 85 10 [1,0,4,0,5,2,9,0,6,8,3] [] [] t50857 = true := by
  decide +kernel
def t50856 : CertTree := (.conflictDup 3 5 8 10)
theorem t50856_ok : checkTreeNode 12 85 10 [1,0,4,9,5,2,0,0,6,8,3] [] [] t50856 = true := by
  decide +kernel
def t50855 : CertTree := (.conflictDup 0 3 8 10)
theorem t50855_ok : checkTreeNode 12 85 10 [1,9,4,0,5,2,0,0,6,8,3] [] [] t50855 = true := by
  decide +kernel
def t50854 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t50854_ok : checkTreeNode 12 85 10 [1,0,4,0,5,2,0,0,6,8,3] [9] [] t50854 = true := by
  decide +kernel
def t50853 : CertTree := (.dual 8 [(1,p 0x1324e610728d1883122082),(1,p 0xa1082)] [])
theorem t50853_ok : checkTreeNode 12 85 10 [1,0,4,0,5,2,0,6,9,8,3] [] [] t50853 = true := by
  decide +kernel
def t50852 : CertTree := (.conflictDup 5 7 9 11)
theorem t50852_ok : checkTreeNode 12 85 10 [1,0,4,0,5,2,9,6,0,8,3] [] [] t50852 = true := by
  decide +kernel
def t50851 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t50851_ok : checkTreeNode 12 85 10 [1,0,4,9,5,2,0,6,0,8,3] [] [] t50851 = true := by
  decide +kernel
def t50850 : CertTree := (.advance 0 2 t86783)
theorem t50850_ok : checkTreeNode 12 85 10 [1,9,4,0,5,2,0,6,0,8,3] [] [] t50850 = true := by
  dsimp only [t50850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86783_ok]
  decide +kernel
def t50849 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t50849_ok : checkTreeNode 12 85 10 [1,0,4,0,5,2,0,6,0,8,3] [9] [] t50849 = true := by
  decide +kernel
def t50624 : CertTree := (.dual 10003 [(179,p 0x2e51cc3c72906922082),(1071,p 0x2641cc3c62905922082),(536,p 0x2239cc34629048a1082)] [])
theorem t50624_ok : checkTreeNode 12 85 10 [1,0,0,6,0,2,0,9,5,3,4] [] [] t50624 = true := by
  decide +kernel
def t50623 : CertTree := (.dual 9998 [(833,p 0x5cb41c520c3c72906922082),(834,p 0x10840629438a1082),(1666,p 0x529438a1082)] [])
theorem t50623_ok : checkTreeNode 12 85 10 [1,0,0,6,0,2,9,0,5,3,4] [] [] t50623 = true := by
  decide +kernel
def t50622 : CertTree := (.dual 10000 [(3333,p 0x153c739848a1082),(1667,p 0x3c739848a1082)] [])
theorem t50622_ok : checkTreeNode 12 85 10 [1,0,0,6,9,2,0,0,5,3,4] [] [] t50622 = true := by
  decide +kernel
def t50621 : CertTree := (.dual 10000 [(714,p 0x5d524e61e314818a3122082),(715,p 0x2a78e730d14a40e1882),(1428,p 0x89e39cc18a50a1082)] [])
theorem t50621_ok : checkTreeNode 12 85 10 [1,0,9,6,0,2,0,0,5,3,4] [] [] t50621 = true := by
  decide +kernel
def t50620 : CertTree := (.advance 0 2 t86507)
theorem t50620_ok : checkTreeNode 12 85 10 [1,9,0,6,0,2,0,0,5,3,4] [] [] t50620 = true := by
  dsimp only [t50620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86507_ok]
  decide +kernel
def t50619 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t50619_ok : checkTreeNode 12 85 10 [1,0,0,6,0,2,0,0,5,3,4] [9] [] t50619 = true := by
  decide +kernel
def t26587 : CertTree := (.advance 9 11 t50868)
theorem t26587_ok : checkTreeNode 12 85 9 [1,7,4,0,0,2,0,5,0,6,3] [] [] t26587 = true := by
  dsimp only [t26587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50868_ok]
  decide +kernel
def t26586 : CertTree := (.branch false t50863 [(1,t50864),(3,t50865),(6,t50866),(8,t50867)])
theorem t26586_ok : checkTreeNode 12 85 9 [1,0,4,0,6,2,0,5,0,7,3] [] [] t26586 = true := by
  dsimp only [t26586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50863_ok,t50864_ok,t50865_ok,t50866_ok,t50867_ok]
  decide +kernel
def t26585 : CertTree := (.conflictDup 0 3 9 11)
theorem t26585_ok : checkTreeNode 12 85 9 [1,6,4,0,0,2,0,5,0,8,3] [] [] t26585 = true := by
  decide +kernel
def t26584 : CertTree := (.dual 5001 [(104,p 0x172d4916a41324e62268c41842082102),(417,p 0x172d4916a41324e61e68c41842082102),(208,p 0x5cb52452904483986922106),(417,p 0x5a941ce71a2108)] [])
theorem t26584_ok : checkTreeNode 12 85 9 [1,6,4,0,0,2,0,5,8,0,3] [] [] t26584 = true := by
  decide +kernel
def t26583 : CertTree := (.conflictDup 1 3 5 7)
theorem t26583_ok : checkTreeNode 12 85 9 [1,6,4,0,0,2,8,5,0,0,3] [] [] t26583 = true := by
  decide +kernel
def t26582 : CertTree := (.conflictDup 1 3 4 6)
theorem t26582_ok : checkTreeNode 12 85 9 [1,6,4,0,8,2,0,5,0,0,3] [] [] t26582 = true := by
  decide +kernel
def t26581 : CertTree := (.dual 4 [(1,p 0x2eb92941120e61a3148)] [])
theorem t26581_ok : checkTreeNode 12 85 9 [1,6,4,8,0,2,0,5,0,0,3] [] [] t26581 = true := by
  decide +kernel
def t26580 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t26580_ok : checkTreeNode 12 85 9 [1,6,4,0,0,2,0,5,0,0,3] [8] [] t26580 = true := by
  decide +kernel
def t26579 : CertTree := (.advance 9 11 t50862)
theorem t26579_ok : checkTreeNode 12 85 9 [1,0,4,0,0,2,5,0,8,6,3] [] [] t26579 = true := by
  dsimp only [t26579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50862_ok]
  decide +kernel
def t26578 : CertTree := (.dual 9998 [(208,p 0xb96940b49c5a4c44f1883122082),(625,p 0xb96940a49c524c44f1883122082),(1250,p 0x4a5234910830e1882)] [])
theorem t26578_ok : checkTreeNode 12 85 9 [1,0,4,0,0,2,5,8,0,6,3] [] [] t26578 = true := by
  decide +kernel
def t26577 : CertTree := (.dual 10009 [(125,p 0xbae5a0e2d0616829120831e3882),(188,p 0xbae5a0e2d0614829120831e3882),(125,p 0xbae5a0e2d061482911c831a3082),(1250,p 0xba2420e14840e1882)] [])
theorem t26577_ok : checkTreeNode 12 85 9 [1,0,4,0,8,2,5,0,0,6,3] [] [] t26577 = true := by
  decide +kernel
def t26576 : CertTree := (.advance 9 11 t50861)
theorem t26576_ok : checkTreeNode 12 85 9 [1,0,4,8,0,2,5,0,0,6,3] [] [] t26576 = true := by
  dsimp only [t26576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50861_ok]
  decide +kernel
def t26575 : CertTree := (.conflictDup 0 2 9 11)
theorem t26575_ok : checkTreeNode 12 85 9 [1,8,4,0,0,2,5,0,0,6,3] [] [] t26575 = true := by
  decide +kernel
def t26574 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t26574_ok : checkTreeNode 12 85 9 [1,0,4,0,0,2,5,0,0,6,3] [8] [] t26574 = true := by
  decide +kernel
def t26573 : CertTree := (.dual 10001 [(127,p 0x5cb41c5a0c4cf1c831a3082),(443,p 0x5cb41c5a0c44f1c83122082),(126,p 0x5ca41c4a0c3cf1883122082),(1329,p 0x421034910830e1882)] [])
theorem t26573_ok : checkTreeNode 12 85 9 [1,0,4,0,0,2,5,0,6,8,3] [] [] t26573 = true := by
  decide +kernel
def t26572 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t26572_ok : checkTreeNode 12 85 9 [1,0,4,0,0,2,5,8,6,0,3] [] [] t26572 = true := by
  decide +kernel
def t26571 : CertTree := (.dual 10007 [(455,p 0x172d492e5a0e2d061682911c831e3882),(1136,p 0x172d4922420e14840e1882)] [])
theorem t26571_ok : checkTreeNode 12 85 9 [1,0,4,0,8,2,5,0,6,0,3] [] [] t26571 = true := by
  decide +kernel
def t26570 : CertTree := (.dual 20 [(1,p 0x172d492a4a0e25061e394818a3122082),(1,p 0x172d492a4a0e25061e314814a3122082),(1,p 0x172d49264a0e25061e314814a3122082),(1,p 0x2d4a0a1082)] [])
theorem t26570_ok : checkTreeNode 12 85 9 [1,0,4,8,0,2,5,0,6,0,3] [] [] t26570 = true := by
  decide +kernel
def t26569 : CertTree := (.dual 9998 [(135,p 0x172d492e5a0e2d062678e41862083102),(946,p 0x172d49264a0e25061e68841842082102),(405,p 0x5cb52499083884187922106),(406,p 0xb96a4884207922106),(405,p 0xb96a4884206922106)] [])
theorem t26569_ok : checkTreeNode 12 85 9 [1,8,4,0,0,2,5,0,6,0,3] [] [] t26569 = true := by
  decide +kernel
def t26568 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t26568_ok : checkTreeNode 12 85 9 [1,0,4,0,0,2,5,0,6,0,3] [8] [] t26568 = true := by
  decide +kernel
def t26567 : CertTree := (.advance 9 11 t50860)
theorem t26567_ok : checkTreeNode 12 85 9 [1,0,4,0,5,2,0,0,8,6,3] [] [] t26567 = true := by
  dsimp only [t26567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50860_ok]
  decide +kernel
def t26566 : CertTree := (.advance 9 11 t50859)
theorem t26566_ok : checkTreeNode 12 85 9 [1,0,4,0,5,2,0,8,0,6,3] [] [] t26566 = true := by
  dsimp only [t26566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50859_ok]
  decide +kernel
def t26565 : CertTree := (.dual 10009 [(125,p 0xbae5a0e2d0616829120831e3882),(188,p 0xbae5a0e2d0614829120831e3882),(125,p 0xbae5a0e2d061482911c831a3082),(1250,p 0xba2420e14840e1882)] [])
theorem t26565_ok : checkTreeNode 12 85 9 [1,0,4,0,5,2,8,0,0,6,3] [] [] t26565 = true := by
  decide +kernel
def t26564 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t26564_ok : checkTreeNode 12 85 9 [1,0,4,8,5,2,0,0,0,6,3] [] [] t26564 = true := by
  decide +kernel
def t26563 : CertTree := (.conflictDup 0 2 9 11)
theorem t26563_ok : checkTreeNode 12 85 9 [1,8,4,0,5,2,0,0,0,6,3] [] [] t26563 = true := by
  decide +kernel
def t26562 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t26562_ok : checkTreeNode 12 85 9 [1,0,4,0,5,2,0,0,0,6,3] [8] [] t26562 = true := by
  decide +kernel
def t26561 : CertTree := (.branch false t50854 [(1,t50855),(3,t50856),(6,t50857),(7,t50858)])
theorem t26561_ok : checkTreeNode 12 85 9 [1,0,4,0,5,2,0,0,6,8,3] [] [] t26561 = true := by
  dsimp only [t26561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50854_ok,t50855_ok,t50856_ok,t50857_ok,t50858_ok]
  decide +kernel
def t26560 : CertTree := (.dual 8 [(1,p 0x172d4916a41324e610728d1883122082),(1,p 0x294a0a1082)] [])
theorem t26560_ok : checkTreeNode 12 85 9 [1,0,4,0,5,2,0,8,6,0,3] [] [] t26560 = true := by
  decide +kernel
def t26559 : CertTree := (.dual 10007 [(455,p 0x172d492e5a0e2d061682911c831e3882),(1136,p 0x172d4922420e14840e1882)] [])
theorem t26559_ok : checkTreeNode 12 85 9 [1,0,4,0,5,2,8,0,6,0,3] [] [] t26559 = true := by
  decide +kernel
def t26558 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t26558_ok : checkTreeNode 12 85 9 [1,0,4,8,5,2,0,0,6,0,3] [] [] t26558 = true := by
  decide +kernel
def t26557 : CertTree := (.dual 33 [(1,p 0x172d492e992730939478c41862083102),(1,p 0x172d492e992730839478c41862083102),(7,p 0xb94a4933c73982108)] [])
theorem t26557_ok : checkTreeNode 12 85 9 [1,8,4,0,5,2,0,0,6,0,3] [] [] t26557 = true := by
  decide +kernel
def t26556 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t26556_ok : checkTreeNode 12 85 9 [1,0,4,0,5,2,0,0,6,0,3] [8] [] t26556 = true := by
  decide +kernel
def t26555 : CertTree := (.branch false t50849 [(1,t50850),(3,t50851),(6,t50852),(8,t50853)])
theorem t26555_ok : checkTreeNode 12 85 9 [1,0,4,0,5,2,0,6,0,8,3] [] [] t26555 = true := by
  dsimp only [t26555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50849_ok,t50850_ok,t50851_ok,t50852_ok,t50853_ok]
  decide +kernel
def t26554 : CertTree := (.dual 10002 [(403,p 0x172d4916a41324e612728d1883162882),(726,p 0x172d4916a41320e610728d18830e1882),(323,p 0x172d4916a4111ce60e728d14830e1882),(1290,p 0x294a0a1082)] [])
theorem t26554_ok : checkTreeNode 12 85 9 [1,0,4,0,5,2,0,6,8,0,3] [] [] t26554 = true := by
  decide +kernel
def t26553 : CertTree := (.dual 9998 [(294,p 0x175cb4a05a4e29261492911c831a3082),(294,p 0x175cb4a0524e252612928f18831a3082),(588,p 0xbae4a5018840e1882),(883,p 0x1725290a1082),(882,p 0x5294)] [])
theorem t26553_ok : checkTreeNode 12 85 9 [1,0,4,0,5,2,8,6,0,0,3] [] [] t26553 = true := by
  decide +kernel
def t26552 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t26552_ok : checkTreeNode 12 85 9 [1,0,4,8,5,2,0,6,0,0,3] [] [] t26552 = true := by
  decide +kernel
def t26551 : CertTree := (.dual 10001 [(357,p 0x175cb4a0b92730939478c41862083102),(536,p 0x175cb4a0990730839468c41852082902),(357,p 0x174c94a039ce),(1607,p 0x5c94a439ce)] [])
theorem t26551_ok : checkTreeNode 12 85 9 [1,8,4,0,5,2,0,6,0,0,3] [] [] t26551 = true := by
  decide +kernel
def t26550 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t26550_ok : checkTreeNode 12 85 9 [1,0,4,0,5,2,0,6,0,0,3] [8] [] t26550 = true := by
  decide +kernel
def t26411 : CertTree := (.branch false t50619 [(1,t50620),(2,t50621),(4,t50622),(6,t50623),(7,t50624)])
theorem t26411_ok : checkTreeNode 12 85 9 [1,0,0,6,0,2,0,0,5,3,4] [] [] t26411 = true := by
  dsimp only [t26411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50619_ok,t50620_ok,t50621_ok,t50622_ok,t50623_ok,t50624_ok]
  decide +kernel
def t13153 : CertTree := (.dual 10000 [(769,p 0x2641cc44d1883122082),(385,p 0x2241cc3cd1083122082),(384,p 0x2241cc3c910830e1882),(385,p 0x1e39cc34910830e1882)] [])
theorem t13153_ok : checkTreeNode 12 85 8 [1,0,4,0,0,2,0,5,7,6,3] [] [] t13153 = true := by
  decide +kernel
def t13152 : CertTree := (.conflictDup 5 7 9 11)
theorem t13152_ok : checkTreeNode 12 85 8 [1,0,4,0,0,2,7,5,0,6,3] [] [] t13152 = true := by
  decide +kernel
def t13151 : CertTree := (.conflictDup 4 6 9 11)
theorem t13151_ok : checkTreeNode 12 85 8 [1,0,4,0,7,2,0,5,0,6,3] [] [] t13151 = true := by
  decide +kernel
def t13150 : CertTree := (.dual 10002 [(114,p 0xb9694172ce622414820a31a3082),(113,p 0xb96941324e622314818a3122082),(909,p 0xb96941320e61e314818a3122082),(455,p 0x1525282241cc18a5122082)] [])
theorem t13150_ok : checkTreeNode 12 85 8 [1,0,4,7,0,2,0,5,0,6,3] [] [] t13150 = true := by
  decide +kernel
def t13149 : CertTree := (.advance 0 2 t26587)
theorem t13149_ok : checkTreeNode 12 85 8 [1,7,4,0,0,2,0,5,0,6,3] [] [] t13149 = true := by
  dsimp only [t13149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26587_ok]
  decide +kernel
def t13148 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t13148_ok : checkTreeNode 12 85 8 [1,0,4,0,0,2,0,5,0,6,3] [7] [] t13148 = true := by
  decide +kernel
def t13147 : CertTree := (.advance 4 6 t26586)
theorem t13147_ok : checkTreeNode 12 85 8 [1,0,4,0,6,2,0,5,0,7,3] [] [] t13147 = true := by
  dsimp only [t13147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26586_ok]
  decide +kernel
def t13146 : CertTree := (.dual 10002 [(1061,p 0x172d4916a41320e610728d1883122082),(151,p 0x172d4916a41320e610728d18830e1882),(152,p 0x172d4916a41320e60e728b14830e1882),(606,p 0x2e52921ce70e1882)] [])
theorem t13146_ok : checkTreeNode 12 85 8 [1,0,4,0,6,2,0,5,7,0,3] [] [] t13146 = true := by
  decide +kernel
def t13145 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f1883162882),(1,p 0x5d72d2812938d1483122082),(2,p 0x2eb96940d1083122082),(3,p 0x2e5a5214840e1882),(1,p 0x5a9410840a1082)] [])
theorem t13145_ok : checkTreeNode 12 85 8 [1,0,4,0,6,2,7,5,0,0,3] [] [] t13145 = true := by
  decide +kernel
def t13144 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t13144_ok : checkTreeNode 12 85 8 [1,0,4,7,6,2,0,5,0,0,3] [] [] t13144 = true := by
  decide +kernel
def t13143 : CertTree := (.conflictDup 0 2 4 6)
theorem t13143_ok : checkTreeNode 12 85 8 [1,7,4,0,6,2,0,5,0,0,3] [] [] t13143 = true := by
  decide +kernel
def t13142 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t13142_ok : checkTreeNode 12 85 8 [1,0,4,0,6,2,0,5,0,0,3] [7] [] t13142 = true := by
  decide +kernel
def t13141 : CertTree := (.branch false t26580 [(3,t26581),(4,t26582),(6,t26583),(8,t26584),(9,t26585)])
theorem t13141_ok : checkTreeNode 12 85 8 [1,6,4,0,0,2,0,5,0,0,3] [] [] t13141 = true := by
  dsimp only [t13141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26580_ok,t26581_ok,t26582_ok,t26583_ok,t26584_ok,t26585_ok]
  decide +kernel
def t13140 : CertTree := (.branch false t26574 [(1,t26575),(3,t26576),(4,t26577),(7,t26578),(8,t26579)])
theorem t13140_ok : checkTreeNode 12 85 8 [1,0,4,0,0,2,5,0,0,6,3] [] [] t13140 = true := by
  dsimp only [t13140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26574_ok,t26575_ok,t26576_ok,t26577_ok,t26578_ok,t26579_ok]
  decide +kernel
def t13139 : CertTree := (.branch false t26568 [(1,t26569),(3,t26570),(4,t26571),(7,t26572),(9,t26573)])
theorem t13139_ok : checkTreeNode 12 85 8 [1,0,4,0,0,2,5,0,6,0,3] [] [] t13139 = true := by
  dsimp only [t13139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26568_ok,t26569_ok,t26570_ok,t26571_ok,t26572_ok,t26573_ok]
  decide +kernel
def t13138 : CertTree := (.branch false t26562 [(1,t26563),(3,t26564),(6,t26565),(7,t26566),(8,t26567)])
theorem t13138_ok : checkTreeNode 12 85 8 [1,0,4,0,5,2,0,0,0,6,3] [] [] t13138 = true := by
  dsimp only [t13138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26562_ok,t26563_ok,t26564_ok,t26565_ok,t26566_ok,t26567_ok]
  decide +kernel
def t13137 : CertTree := (.branch false t26556 [(1,t26557),(3,t26558),(6,t26559),(7,t26560),(9,t26561)])
theorem t13137_ok : checkTreeNode 12 85 8 [1,0,4,0,5,2,0,0,6,0,3] [] [] t13137 = true := by
  dsimp only [t13137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26556_ok,t26557_ok,t26558_ok,t26559_ok,t26560_ok,t26561_ok]
  decide +kernel
def t13136 : CertTree := (.branch false t26550 [(1,t26551),(3,t26552),(6,t26553),(8,t26554),(9,t26555)])
theorem t13136_ok : checkTreeNode 12 85 8 [1,0,4,0,5,2,0,6,0,0,3] [] [] t13136 = true := by
  dsimp only [t13136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26550_ok,t26551_ok,t26552_ok,t26553_ok,t26554_ok,t26555_ok]
  decide +kernel
def t13086 : CertTree := (.advance 8 10 t26411)
theorem t13086_ok : checkTreeNode 12 85 8 [1,0,0,6,0,2,0,0,5,3,4] [] [] t13086 = true := by
  dsimp only [t13086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26411_ok]
  decide +kernel
def t5803 : CertTree := (.branch false t13148 [(1,t13149),(3,t13150),(4,t13151),(6,t13152),(8,t13153)])
theorem t5803_ok : checkTreeNode 12 85 7 [1,0,4,0,0,2,0,5,0,6,3] [] [] t5803 = true := by
  dsimp only [t5803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13148_ok,t13149_ok,t13150_ok,t13151_ok,t13152_ok,t13153_ok]
  decide +kernel
def t5802 : CertTree := (.dual 10002 [(625,p 0x2e5a922d482649cc44d1883122082),(625,p 0x2e5a922d482641cc3cd1483122082),(313,p 0x2e5a922d482241cc34910830e1882),(312,p 0x5a9418a50e1882)] [])
theorem t5802_ok : checkTreeNode 12 85 7 [1,0,4,0,0,2,0,5,6,0,3] [] [] t5802 = true := by
  decide +kernel
def t5801 : CertTree := (.dual 10006 [(455,p 0x2eb96940b49c5a4c4d11c831a3082),(1363,p 0xbaa4a5034910830e1882)] [])
theorem t5801_ok : checkTreeNode 12 85 7 [1,0,4,0,0,2,6,5,0,0,3] [] [] t5801 = true := by
  decide +kernel
def t5800 : CertTree := (.branch false t13142 [(1,t13143),(3,t13144),(6,t13145),(8,t13146),(9,t13147)])
theorem t5800_ok : checkTreeNode 12 85 7 [1,0,4,0,6,2,0,5,0,0,3] [] [] t5800 = true := by
  dsimp only [t5800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13142_ok,t13143_ok,t13144_ok,t13145_ok,t13146_ok,t13147_ok]
  decide +kernel
def t5799 : CertTree := (.dual 10002 [(119,p 0x2eb9694172ce622414820a31e3882),(179,p 0x2eb96941320e61e314818a3122082),(892,p 0x2eb96941320e61e314814a3122082),(179,p 0x2eb94941120e61a314814a3122082),(179,p 0x1725292241cc18a5122082)] [])
theorem t5799_ok : checkTreeNode 12 85 7 [1,0,4,6,0,2,0,5,0,0,3] [] [] t5799 = true := by
  decide +kernel
def t5798 : CertTree := (.advance 0 2 t13141)
theorem t5798_ok : checkTreeNode 12 85 7 [1,6,4,0,0,2,0,5,0,0,3] [] [] t5798 = true := by
  dsimp only [t5798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13141_ok]
  decide +kernel
def t5797 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f1883162882),(1,p 0x5d72d282641cc3cd1483122082),(2,p 0x5d72d282241cc3cd1083122082),(3,p 0x5cb4a488e730d14840e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t5797_ok : checkTreeNode 12 85 7 [1,0,4,0,0,2,0,5,0,0,3] [6] [] t5797 = true := by
  decide +kernel
def t5796 : CertTree := (.advance 5 7 t13140)
theorem t5796_ok : checkTreeNode 12 85 7 [1,0,4,0,0,2,5,0,0,6,3] [] [] t5796 = true := by
  dsimp only [t5796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13140_ok]
  decide +kernel
def t5795 : CertTree := (.advance 5 7 t13139)
theorem t5795_ok : checkTreeNode 12 85 7 [1,0,4,0,0,2,5,0,6,0,3] [] [] t5795 = true := by
  dsimp only [t5795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13139_ok]
  decide +kernel
def t5794 : CertTree := (.dual 10000 [(511,p 0x2eb96940b49c5a4c44f1c831a3082),(57,p 0x2eb96940b49c5a4c44f1483122082),(227,p 0xbae4a503c91083121882),(569,p 0x2e5a523c910830e1882),(568,p 0x2e4a5210840a1082)] [])
theorem t5794_ok : checkTreeNode 12 85 7 [1,0,4,0,0,2,5,6,0,0,3] [] [] t5794 = true := by
  decide +kernel
def t5793 : CertTree := (.dual 10000 [(511,p 0x2ebae5a0e2d0610828f1c831a3082),(57,p 0x2ebae5a0e2d0610828f1483122082),(227,p 0x175d321071083091083121882),(569,p 0x175d1210710830910830e1882),(568,p 0x2e4a5210840a1082)] [])
theorem t5793_ok : checkTreeNode 12 85 7 [1,0,4,0,6,2,5,0,0,0,3] [] [] t5793 = true := by
  decide +kernel
def t5792 : CertTree := (.dual 10003 [(417,p 0x2ebae520e25061e39481ca3122082),(625,p 0x2ebaa4a0e21061e314818a3122082),(625,p 0x175d3210710830d14a4122082)] [])
theorem t5792_ok : checkTreeNode 12 85 7 [1,0,4,6,0,2,5,0,0,0,3] [] [] t5792 = true := by
  decide +kernel
def t5791 : CertTree := (.conflictDup 0 2 5 7)
theorem t5791_ok : checkTreeNode 12 85 7 [1,6,4,0,0,2,5,0,0,0,3] [] [] t5791 = true := by
  decide +kernel
def t5790 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f1883162882),(1,p 0x5d75c941c420c3cd1483122082),(2,p 0x5d75c841c420c3cd1083122082),(3,p 0xbae890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t5790_ok : checkTreeNode 12 85 7 [1,0,4,0,0,2,5,0,0,0,3] [6] [] t5790 = true := by
  decide +kernel
def t5789 : CertTree := (.advance 4 6 t13138)
theorem t5789_ok : checkTreeNode 12 85 7 [1,0,4,0,5,2,0,0,0,6,3] [] [] t5789 = true := by
  dsimp only [t5789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13138_ok]
  decide +kernel
def t5788 : CertTree := (.advance 4 6 t13137)
theorem t5788_ok : checkTreeNode 12 85 7 [1,0,4,0,5,2,0,0,6,0,3] [] [] t5788 = true := by
  dsimp only [t5788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13137_ok]
  decide +kernel
def t5787 : CertTree := (.advance 4 6 t13136)
theorem t5787_ok : checkTreeNode 12 85 7 [1,0,4,0,5,2,0,6,0,0,3] [] [] t5787 = true := by
  dsimp only [t5787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13136_ok]
  decide +kernel
def t5786 : CertTree := (.dual 10000 [(511,p 0x2ebae5a0e2d0610828f1c831a3082),(57,p 0x2ebae5a0e2d0610828f1483122082),(227,p 0x175d321071083091083121882),(569,p 0x175d1210710830910830e1882),(568,p 0x2e4a5210840a1082)] [])
theorem t5786_ok : checkTreeNode 12 85 7 [1,0,4,0,5,2,6,0,0,0,3] [] [] t5786 = true := by
  decide +kernel
def t5785 : CertTree := (.dual 48 [(2,p 0x175d75c939841ca1ce4162882),(1,p 0xbaeba641cc1ce5122082),(2,p 0xbaeba241cc1ce5122082),(3,p 0x5d74511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t5785_ok : checkTreeNode 12 85 7 [1,0,4,6,5,2,0,0,0,0,3] [] [] t5785 = true := by
  decide +kernel
def t5784 : CertTree := (.conflictDup 0 2 4 6)
theorem t5784_ok : checkTreeNode 12 85 7 [1,6,4,0,5,2,0,0,0,0,3] [] [] t5784 = true := by
  decide +kernel
def t5783 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f1883162882),(1,p 0x5d75d320e60e728d1483122082),(2,p 0x5d75d120e60e728d1083122082),(3,p 0xbae8a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t5783_ok : checkTreeNode 12 85 7 [1,0,4,0,5,2,0,0,0,0,3] [6] [] t5783 = true := by
  decide +kernel
def t5774 : CertTree := (.dual 10001 [(234,p 0x5cb39879e6922082),(351,p 0x54739879a5922082),(351,p 0x4c739879a58e1882),(204,p 0x4c739879a48e1882),(410,p 0x3c739869648e1882),(146,p 0x3c739869648a1082),(29,p 0x3c739869638a1082),(1140,p 0x739c59238a1082)] [])
theorem t5774_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,0,6,5,3,4] [] [] t5774 = true := by
  decide +kernel
def t5773 : CertTree := (.conflictDup 5 7 8 10)
theorem t5773_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,6,0,5,3,4] [] [] t5773 = true := by
  decide +kernel
def t5772 : CertTree := (.conflictDup 4 6 8 10)
theorem t5772_ok : checkTreeNode 12 85 7 [1,0,0,0,6,2,0,0,5,3,4] [] [] t5772 = true := by
  decide +kernel
def t5771 : CertTree := (.advance 9 11 t13086)
theorem t5771_ok : checkTreeNode 12 85 7 [1,0,0,6,0,2,0,0,5,3,4] [] [] t5771 = true := by
  dsimp only [t5771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13086_ok]
  decide +kernel
def t5770 : CertTree := (.dual 10000 [(769,p 0xbaa49cc3cd1883122082),(385,p 0xa9e39cc3cd10830e1882),(577,p 0x99e39cc34910830e1882),(384,p 0x89e39cc34910830a1082),(385,p 0x2278e730d10840a1082)] [])
theorem t5770_ok : checkTreeNode 12 85 7 [1,0,6,0,0,2,0,0,5,3,4] [] [] t5770 = true := by
  decide +kernel
def t5769 : CertTree := (.conflictDup 0 2 9 11)
theorem t5769_ok : checkTreeNode 12 85 7 [1,6,0,0,0,2,0,0,5,3,4] [] [] t5769 = true := by
  decide +kernel
def t5768 : CertTree := (.dual 48 [(2,p 0x175c939889e6962882),(1,p 0x174c839879a5922082),(2,p 0x1744839879a4922082),(3,p 0x1144739869638e1882),(1,p 0x88e738b10840a1082)] [])
theorem t5768_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,0,0,5,3,4] [6] [] t5768 = true := by
  decide +kernel
def t2134 : CertTree := (.branch false t5797 [(1,t5798),(3,t5799),(4,t5800),(6,t5801),(8,t5802),(9,t5803)])
theorem t2134_ok : checkTreeNode 12 85 6 [1,0,4,0,0,2,0,5,0,0,3] [] [] t2134 = true := by
  dsimp only [t2134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5797_ok,t5798_ok,t5799_ok,t5800_ok,t5801_ok,t5802_ok,t5803_ok]
  decide +kernel
def t2133 : CertTree := (.branch false t5790 [(1,t5791),(3,t5792),(4,t5793),(7,t5794),(8,t5795),(9,t5796)])
theorem t2133_ok : checkTreeNode 12 85 6 [1,0,4,0,0,2,5,0,0,0,3] [] [] t2133 = true := by
  dsimp only [t2133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5790_ok,t5791_ok,t5792_ok,t5793_ok,t5794_ok,t5795_ok,t5796_ok]
  decide +kernel
def t2132 : CertTree := (.branch false t5783 [(1,t5784),(3,t5785),(6,t5786),(7,t5787),(8,t5788),(9,t5789)])
theorem t2132_ok : checkTreeNode 12 85 6 [1,0,4,0,5,2,0,0,0,0,3] [] [] t2132 = true := by
  dsimp only [t2132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5783_ok,t5784_ok,t5785_ok,t5786_ok,t5787_ok,t5788_ok,t5789_ok]
  decide +kernel
def t2131 : CertTree := (.dual 10002 [(833,p 0x5d75d324e61e314818a3122082),(500,p 0x5d74d120e61e314818a3122082),(334,p 0xbae9a241cc18a5122082),(333,p 0xa52839ce)] [])
theorem t2131_ok : checkTreeNode 12 85 6 [1,0,4,5,0,2,0,0,0,0,3] [] [] t2131 = true := by
  decide +kernel
def t2130 : CertTree := (.dual 2 [(1,p 0x174d33c73986922106)] [])
theorem t2130_ok : checkTreeNode 12 85 6 [1,5,4,0,0,2,0,0,0,0,3] [] [] t2130 = true := by
  decide +kernel
def t2129 : CertTree := (.dual 48 [(2,p 0xbaebae49cc44f1883162882),(1,p 0xbaeba641cc3cd1483122082),(2,p 0xbaeba241cc3cd1083122082),(3,p 0x2eba288e730d14840e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t2129_ok : checkTreeNode 12 85 6 [1,0,4,0,0,2,0,0,0,0,3] [5] [] t2129 = true := by
  decide +kernel
def t2127 : CertTree := (.branch false t5768 [(1,t5769),(2,t5770),(3,t5771),(4,t5772),(6,t5773),(7,t5774)])
theorem t2127_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,0,0,5,3,4] [] [] t2127 = true := by
  dsimp only [t2127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5768_ok,t5769_ok,t5770_ok,t5771_ok,t5772_ok,t5773_ok,t5774_ok]
  decide +kernel
end Pure12L85
