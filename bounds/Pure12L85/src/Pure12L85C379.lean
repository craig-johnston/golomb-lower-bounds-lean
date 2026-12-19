import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209762 : CertTree := (.conflictDup 3 5 7 9)
theorem t209762_ok : checkTreeNode 12 85 16 [1,6,0,10,8,4,5,15,3,11,2] [] [] t209762 = true := by
  decide +kernel
def t209761 : CertTree := (.conflictDup 0 3 3 6)
theorem t209761_ok : checkTreeNode 12 85 16 [1,6,15,10,8,4,5,0,3,11,2] [] [] t209761 = true := by
  decide +kernel
def t209760 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209760_ok : checkTreeNode 12 85 16 [1,6,0,10,8,4,5,0,3,11,2] [15] [] t209760 = true := by
  decide +kernel
def t206327 : CertTree := (.conflictDup 4 7 7 11)
theorem t206327_ok : checkTreeNode 12 85 15 [1,0,6,12,11,4,9,14,3,5,2] [] [] t206327 = true := by
  decide +kernel
def t206326 : CertTree := (.conflictDup 0 2 4 6)
theorem t206326_ok : checkTreeNode 12 85 15 [1,14,6,12,11,4,9,0,3,5,2] [] [] t206326 = true := by
  decide +kernel
def t206325 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t206325_ok : checkTreeNode 12 85 15 [1,0,6,12,11,4,9,0,3,5,2] [14] [] t206325 = true := by
  decide +kernel
def t206324 : CertTree := (.conflictDup 4 7 7 11)
theorem t206324_ok : checkTreeNode 12 85 15 [1,0,6,12,9,4,11,14,3,5,2] [] [] t206324 = true := by
  decide +kernel
def t206323 : CertTree := (.conflictDup 0 2 5 7)
theorem t206323_ok : checkTreeNode 12 85 15 [1,14,6,12,9,4,11,0,3,5,2] [] [] t206323 = true := by
  decide +kernel
def t206322 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t206322_ok : checkTreeNode 12 85 15 [1,0,6,12,9,4,11,0,3,5,2] [14] [] t206322 = true := by
  decide +kernel
def t206321 : CertTree := (.conflictDup 3 6 7 11)
theorem t206321_ok : checkTreeNode 12 85 15 [1,0,6,11,9,4,12,14,3,5,2] [] [] t206321 = true := by
  decide +kernel
def t206320 : CertTree := (.conflictDup 1 3 3 5)
theorem t206320_ok : checkTreeNode 12 85 15 [1,14,6,11,9,4,12,0,3,5,2] [] [] t206320 = true := by
  decide +kernel
def t206319 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t206319_ok : checkTreeNode 12 85 15 [1,0,6,11,9,4,12,0,3,5,2] [14] [] t206319 = true := by
  decide +kernel
def t206318 : CertTree := (.conflictDup 2 4 7 9)
theorem t206318_ok : checkTreeNode 12 85 15 [1,7,11,6,0,4,5,14,3,10,2] [] [] t206318 = true := by
  decide +kernel
def t206317 : CertTree := (.conflictDup 1 3 4 6)
theorem t206317_ok : checkTreeNode 12 85 15 [1,7,11,6,14,4,5,0,3,10,2] [] [] t206317 = true := by
  decide +kernel
def t206316 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t206316_ok : checkTreeNode 12 85 15 [1,7,11,6,0,4,5,0,3,10,2] [14] [] t206316 = true := by
  decide +kernel
def t206315 : CertTree := (.branch false t209760 [(2,t209761),(7,t209762)])
theorem t206315_ok : checkTreeNode 12 85 15 [1,6,0,10,8,4,5,0,3,11,2] [] [] t206315 = true := by
  dsimp only [t206315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209760_ok,t209761_ok,t209762_ok]
  decide +kernel
def t206314 : CertTree := (.conflictDup 1 3 7 9)
theorem t206314_ok : checkTreeNode 12 85 15 [1,6,11,8,0,4,5,14,3,10,2] [] [] t206314 = true := by
  decide +kernel
def t206313 : CertTree := (.conflictDup 0 3 4 6)
theorem t206313_ok : checkTreeNode 12 85 15 [1,6,11,8,14,4,5,0,3,10,2] [] [] t206313 = true := by
  decide +kernel
def t206312 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t206312_ok : checkTreeNode 12 85 15 [1,6,11,8,0,4,5,0,3,10,2] [14] [] t206312 = true := by
  decide +kernel
def t196900 : CertTree := (.branch false t206325 [(1,t206326),(7,t206327)])
theorem t196900_ok : checkTreeNode 12 85 14 [1,0,6,12,11,4,9,0,3,5,2] [] [] t196900 = true := by
  dsimp only [t196900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206325_ok,t206326_ok,t206327_ok]
  decide +kernel
def t196899 : CertTree := (.branch false t206322 [(1,t206323),(7,t206324)])
theorem t196899_ok : checkTreeNode 12 85 14 [1,0,6,12,9,4,11,0,3,5,2] [] [] t196899 = true := by
  dsimp only [t196899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206322_ok,t206323_ok,t206324_ok]
  decide +kernel
def t196898 : CertTree := (.branch false t206319 [(1,t206320),(7,t206321)])
theorem t196898_ok : checkTreeNode 12 85 14 [1,0,6,11,9,4,12,0,3,5,2] [] [] t196898 = true := by
  dsimp only [t196898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206319_ok,t206320_ok,t206321_ok]
  decide +kernel
def t196897 : CertTree := (.branch false t206316 [(4,t206317),(7,t206318)])
theorem t196897_ok : checkTreeNode 12 85 14 [1,7,11,6,0,4,5,0,3,10,2] [] [] t196897 = true := by
  dsimp only [t196897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206316_ok,t206317_ok,t206318_ok]
  decide +kernel
def t196896 : CertTree := (.advance 8 10 t206315)
theorem t196896_ok : checkTreeNode 12 85 14 [1,6,0,10,8,4,5,0,3,11,2] [] [] t196896 = true := by
  dsimp only [t196896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206315_ok]
  decide +kernel
def t196895 : CertTree := (.branch false t206312 [(4,t206313),(7,t206314)])
theorem t196895_ok : checkTreeNode 12 85 14 [1,6,11,8,0,4,5,0,3,10,2] [] [] t196895 = true := by
  dsimp only [t196895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206312_ok,t206313_ok,t206314_ok]
  decide +kernel
def t176928 : CertTree := (.conflictDup 4 6 7 9)
theorem t176928_ok : checkTreeNode 12 85 13 [1,0,6,0,11,4,9,12,3,5,2] [] [] t176928 = true := by
  decide +kernel
def t176927 : CertTree := (.advance 5 7 t196900)
theorem t176927_ok : checkTreeNode 12 85 13 [1,0,6,12,11,4,9,0,3,5,2] [] [] t176927 = true := by
  dsimp only [t176927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196900_ok]
  decide +kernel
def t176926 : CertTree := (.conflictDup 0 2 5 7)
theorem t176926_ok : checkTreeNode 12 85 13 [1,12,6,0,11,4,9,0,3,5,2] [] [] t176926 = true := by
  decide +kernel
def t176925 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t176925_ok : checkTreeNode 12 85 13 [1,0,6,0,11,4,9,0,3,5,2] [12] [] t176925 = true := by
  decide +kernel
def t176924 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t176924_ok : checkTreeNode 12 85 13 [1,0,6,11,0,4,9,12,3,5,2] [] [] t176924 = true := by
  decide +kernel
def t176923 : CertTree := (.dual 16 [(1,p 0x2e5a0e2906122082),(5,p 0x21080a1082)] [])
theorem t176923_ok : checkTreeNode 12 85 13 [1,0,6,11,12,4,9,0,3,5,2] [] [] t176923 = true := by
  decide +kernel
def t176922 : CertTree := (.conflictDup 0 2 5 7)
theorem t176922_ok : checkTreeNode 12 85 13 [1,12,6,11,0,4,9,0,3,5,2] [] [] t176922 = true := by
  decide +kernel
def t176921 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t176921_ok : checkTreeNode 12 85 13 [1,0,6,11,0,4,9,0,3,5,2] [12] [] t176921 = true := by
  decide +kernel
def t176920 : CertTree := (.conflictDup 5 7 7 9)
theorem t176920_ok : checkTreeNode 12 85 13 [1,0,6,0,9,4,11,12,3,5,2] [] [] t176920 = true := by
  decide +kernel
def t176919 : CertTree := (.advance 4 6 t196899)
theorem t176919_ok : checkTreeNode 12 85 13 [1,0,6,12,9,4,11,0,3,5,2] [] [] t176919 = true := by
  dsimp only [t176919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196899_ok]
  decide +kernel
def t176918 : CertTree := (.conflictDup 0 2 4 6)
theorem t176918_ok : checkTreeNode 12 85 13 [1,12,6,0,9,4,11,0,3,5,2] [] [] t176918 = true := by
  decide +kernel
def t176917 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t176917_ok : checkTreeNode 12 85 13 [1,0,6,0,9,4,11,0,3,5,2] [12] [] t176917 = true := by
  decide +kernel
def t176916 : CertTree := (.conflictDup 3 5 7 10)
theorem t176916_ok : checkTreeNode 12 85 13 [1,0,6,11,9,4,0,12,3,5,2] [] [] t176916 = true := by
  decide +kernel
def t176915 : CertTree := (.advance 4 6 t196898)
theorem t176915_ok : checkTreeNode 12 85 13 [1,0,6,11,9,4,12,0,3,5,2] [] [] t176915 = true := by
  dsimp only [t176915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196898_ok]
  decide +kernel
def t176914 : CertTree := (.conflictDup 0 2 4 6)
theorem t176914_ok : checkTreeNode 12 85 13 [1,12,6,11,9,4,0,0,3,5,2] [] [] t176914 = true := by
  decide +kernel
def t176913 : CertTree := (.dual 48 [(2,p 0x175c939841ca1ce4162882),(1,p 0xba641cc1ce5122082),(2,p 0xba241cc1ce5122082),(3,p 0x4511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t176913_ok : checkTreeNode 12 85 13 [1,0,6,11,9,4,0,0,3,5,2] [12] [] t176913 = true := by
  decide +kernel
def t176912 : CertTree := (.advance 8 10 t196897)
theorem t176912_ok : checkTreeNode 12 85 13 [1,7,11,6,0,4,5,0,3,10,2] [] [] t176912 = true := by
  dsimp only [t176912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196897_ok]
  decide +kernel
def t176911 : CertTree := (.advance 9 11 t196896)
theorem t176911_ok : checkTreeNode 12 85 13 [1,6,0,10,8,4,5,0,3,11,2] [] [] t176911 = true := by
  dsimp only [t176911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196896_ok]
  decide +kernel
def t176910 : CertTree := (.advance 8 10 t196895)
theorem t176910_ok : checkTreeNode 12 85 13 [1,6,11,8,0,4,5,0,3,10,2] [] [] t176910 = true := by
  dsimp only [t176910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196895_ok]
  decide +kernel
def t143771 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t143771_ok : checkTreeNode 12 85 12 [1,0,9,6,0,4,0,11,3,5,2] [] [] t143771 = true := by
  decide +kernel
def t143770 : CertTree := (.conflictDup 2 4 5 7)
theorem t143770_ok : checkTreeNode 12 85 12 [1,0,9,6,0,4,11,0,3,5,2] [] [] t143770 = true := by
  decide +kernel
def t143769 : CertTree := (.conflictDup 2 4 4 6)
theorem t143769_ok : checkTreeNode 12 85 12 [1,0,9,6,11,4,0,0,3,5,2] [] [] t143769 = true := by
  decide +kernel
def t143768 : CertTree := (.dual 10000 [(3333,p 0x54f1ce61a2948),(3334,p 0x39ce)] [])
theorem t143768_ok : checkTreeNode 12 85 12 [1,11,9,6,0,4,0,0,3,5,2] [] [] t143768 = true := by
  decide +kernel
def t143767 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t143767_ok : checkTreeNode 12 85 12 [1,0,9,6,0,4,0,0,3,5,2] [11] [] t143767 = true := by
  decide +kernel
def t143766 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t143766_ok : checkTreeNode 12 85 12 [1,0,6,0,0,4,9,11,3,5,2] [] [] t143766 = true := by
  decide +kernel
def t143765 : CertTree := (.branch false t176925 [(1,t176926),(3,t176927),(7,t176928)])
theorem t143765_ok : checkTreeNode 12 85 12 [1,0,6,0,11,4,9,0,3,5,2] [] [] t143765 = true := by
  dsimp only [t143765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176925_ok,t176926_ok,t176927_ok,t176928_ok]
  decide +kernel
def t143764 : CertTree := (.branch false t176921 [(1,t176922),(4,t176923),(7,t176924)])
theorem t143764_ok : checkTreeNode 12 85 12 [1,0,6,11,0,4,9,0,3,5,2] [] [] t143764 = true := by
  dsimp only [t143764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176921_ok,t176922_ok,t176923_ok,t176924_ok]
  decide +kernel
def t143763 : CertTree := (.dual 1 [(1,p 0x2108162108)] [])
theorem t143763_ok : checkTreeNode 12 85 12 [1,11,6,0,0,4,9,0,3,5,2] [] [] t143763 = true := by
  decide +kernel
def t143762 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t143762_ok : checkTreeNode 12 85 12 [1,0,6,0,0,4,9,0,3,5,2] [11] [] t143762 = true := by
  decide +kernel
def t143761 : CertTree := (.dual 10000 [(833,p 0x1320e60e728d14830e1882),(1667,p 0x88e730b10830e1882)] [])
theorem t143761_ok : checkTreeNode 12 85 12 [1,0,6,0,9,4,0,11,3,5,2] [] [] t143761 = true := by
  decide +kernel
def t143760 : CertTree := (.branch false t176917 [(1,t176918),(3,t176919),(7,t176920)])
theorem t143760_ok : checkTreeNode 12 85 12 [1,0,6,0,9,4,11,0,3,5,2] [] [] t143760 = true := by
  dsimp only [t143760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176917_ok,t176918_ok,t176919_ok,t176920_ok]
  decide +kernel
def t143759 : CertTree := (.branch false t176913 [(1,t176914),(6,t176915),(7,t176916)])
theorem t143759_ok : checkTreeNode 12 85 12 [1,0,6,11,9,4,0,0,3,5,2] [] [] t143759 = true := by
  dsimp only [t143759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176913_ok,t176914_ok,t176915_ok,t176916_ok]
  decide +kernel
def t143758 : CertTree := (.dual 1 [(1,p 0x44739c2108)] [])
theorem t143758_ok : checkTreeNode 12 85 12 [1,11,6,0,9,4,0,0,3,5,2] [] [] t143758 = true := by
  decide +kernel
def t143757 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t143757_ok : checkTreeNode 12 85 12 [1,0,6,0,9,4,0,0,3,5,2] [11] [] t143757 = true := by
  decide +kernel
def t143756 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t143756_ok : checkTreeNode 12 85 12 [1,0,6,9,0,4,0,11,3,5,2] [] [] t143756 = true := by
  decide +kernel
def t143755 : CertTree := (.conflictDup 2 4 5 7)
theorem t143755_ok : checkTreeNode 12 85 12 [1,0,6,9,0,4,11,0,3,5,2] [] [] t143755 = true := by
  decide +kernel
def t143754 : CertTree := (.conflictDup 2 4 4 6)
theorem t143754_ok : checkTreeNode 12 85 12 [1,0,6,9,11,4,0,0,3,5,2] [] [] t143754 = true := by
  decide +kernel
def t143753 : CertTree := (.dual 10001 [(1667,p 0x173c7398314a),(3333,p 0x113c7398314a)] [])
theorem t143753_ok : checkTreeNode 12 85 12 [1,11,6,9,0,4,0,0,3,5,2] [] [] t143753 = true := by
  decide +kernel
def t143752 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t143752_ok : checkTreeNode 12 85 12 [1,0,6,9,0,4,0,0,3,5,2] [11] [] t143752 = true := by
  decide +kernel
def t143751 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t143751_ok : checkTreeNode 12 85 12 [1,7,0,6,0,4,5,11,3,10,2] [] [] t143751 = true := by
  decide +kernel
def t143750 : CertTree := (.conflictDup 4 6 8 11)
theorem t143750_ok : checkTreeNode 12 85 12 [1,7,0,6,11,4,5,0,3,10,2] [] [] t143750 = true := by
  decide +kernel
def t143749 : CertTree := (.advance 9 11 t176912)
theorem t143749_ok : checkTreeNode 12 85 12 [1,7,11,6,0,4,5,0,3,10,2] [] [] t143749 = true := by
  dsimp only [t143749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176912_ok]
  decide +kernel
def t143748 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t143748_ok : checkTreeNode 12 85 12 [1,7,0,6,0,4,5,0,3,10,2] [11] [] t143748 = true := by
  decide +kernel
def t143747 : CertTree := (.conflictDup 2 4 8 11)
theorem t143747_ok : checkTreeNode 12 85 12 [1,7,10,6,0,4,5,0,3,11,2] [] [] t143747 = true := by
  decide +kernel
def t143746 : CertTree := (.conflictDup 2 4 6 8)
theorem t143746_ok : checkTreeNode 12 85 12 [1,7,10,6,0,4,5,11,3,0,2] [] [] t143746 = true := by
  decide +kernel
def t143745 : CertTree := (.conflictDup 1 3 3 5)
theorem t143745_ok : checkTreeNode 12 85 12 [1,7,10,6,11,4,5,0,3,0,2] [] [] t143745 = true := by
  decide +kernel
def t143744 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t143744_ok : checkTreeNode 12 85 12 [1,7,10,6,0,4,5,0,3,0,2] [11] [] t143744 = true := by
  decide +kernel
def t143743 : CertTree := (.advance 4 6 t176911)
theorem t143743_ok : checkTreeNode 12 85 12 [1,6,0,10,8,4,5,0,3,11,2] [] [] t143743 = true := by
  dsimp only [t143743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176911_ok]
  decide +kernel
def t143742 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t143742_ok : checkTreeNode 12 85 12 [1,6,0,10,8,4,5,11,3,0,2] [] [] t143742 = true := by
  decide +kernel
def t143741 : CertTree := (.conflictDup 1 3 4 7)
theorem t143741_ok : checkTreeNode 12 85 12 [1,6,11,10,8,4,5,0,3,0,2] [] [] t143741 = true := by
  decide +kernel
def t143740 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t143740_ok : checkTreeNode 12 85 12 [1,6,0,10,8,4,5,0,3,0,2] [11] [] t143740 = true := by
  decide +kernel
def t143739 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t143739_ok : checkTreeNode 12 85 12 [1,6,0,8,0,4,5,11,3,10,2] [] [] t143739 = true := by
  decide +kernel
def t143738 : CertTree := (.conflictDup 4 6 8 11)
theorem t143738_ok : checkTreeNode 12 85 12 [1,6,0,8,11,4,5,0,3,10,2] [] [] t143738 = true := by
  decide +kernel
def t143737 : CertTree := (.advance 9 11 t176910)
theorem t143737_ok : checkTreeNode 12 85 12 [1,6,11,8,0,4,5,0,3,10,2] [] [] t143737 = true := by
  dsimp only [t143737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176910_ok]
  decide +kernel
def t143736 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t143736_ok : checkTreeNode 12 85 12 [1,6,0,8,0,4,5,0,3,10,2] [11] [] t143736 = true := by
  decide +kernel
def t143735 : CertTree := (.conflictDup 4 6 8 10)
theorem t143735_ok : checkTreeNode 12 85 12 [1,6,0,8,10,4,5,0,3,11,2] [] [] t143735 = true := by
  decide +kernel
def t143734 : CertTree := (.conflictDup 4 6 7 9)
theorem t143734_ok : checkTreeNode 12 85 12 [1,6,0,8,10,4,5,11,3,0,2] [] [] t143734 = true := by
  decide +kernel
def t143733 : CertTree := (.conflictDup 2 4 4 7)
theorem t143733_ok : checkTreeNode 12 85 12 [1,6,11,8,10,4,5,0,3,0,2] [] [] t143733 = true := by
  decide +kernel
def t143732 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t143732_ok : checkTreeNode 12 85 12 [1,6,0,8,10,4,5,0,3,0,2] [11] [] t143732 = true := by
  decide +kernel
def t143731 : CertTree := (.conflictDup 1 3 8 11)
theorem t143731_ok : checkTreeNode 12 85 12 [1,6,10,8,0,4,5,0,3,11,2] [] [] t143731 = true := by
  decide +kernel
def t143730 : CertTree := (.conflictDup 1 3 6 8)
theorem t143730_ok : checkTreeNode 12 85 12 [1,6,10,8,0,4,5,11,3,0,2] [] [] t143730 = true := by
  decide +kernel
def t143729 : CertTree := (.dual 8 [(1,p 0x2e5a924c941c420c),(1,p 0x172d4926420e)] [])
theorem t143729_ok : checkTreeNode 12 85 12 [1,6,10,8,11,4,5,0,3,0,2] [] [] t143729 = true := by
  decide +kernel
def t143728 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t143728_ok : checkTreeNode 12 85 12 [1,6,10,8,0,4,5,0,3,0,2] [11] [] t143728 = true := by
  decide +kernel
def t143727 : CertTree := (.conflictDup 1 3 8 10)
theorem t143727_ok : checkTreeNode 12 85 12 [1,6,8,10,0,4,5,0,3,11,2] [] [] t143727 = true := by
  decide +kernel
def t143726 : CertTree := (.conflictDup 1 3 7 9)
theorem t143726_ok : checkTreeNode 12 85 12 [1,6,8,10,0,4,5,11,3,0,2] [] [] t143726 = true := by
  decide +kernel
def t143725 : CertTree := (.conflictDup 0 3 4 6)
theorem t143725_ok : checkTreeNode 12 85 12 [1,6,8,10,11,4,5,0,3,0,2] [] [] t143725 = true := by
  decide +kernel
def t143724 : CertTree := (.dual 48 [(2,p 0xb96a4972d071283111ca40c51852882942),(1,p 0x2e5a925c941c420c3c62902946),(2,p 0x172d492e420e21061e3148),(3,p 0xb96a49121071a2948),(1,p 0x16a508420294a)] [])
theorem t143724_ok : checkTreeNode 12 85 12 [1,6,8,10,0,4,5,0,3,0,2] [11] [] t143724 = true := by
  decide +kernel
def t104729 : CertTree := (.branch false t143767 [(1,t143768),(4,t143769),(6,t143770),(7,t143771)])
theorem t104729_ok : checkTreeNode 12 85 11 [1,0,9,6,0,4,0,0,3,5,2] [] [] t104729 = true := by
  dsimp only [t104729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143767_ok,t143768_ok,t143769_ok,t143770_ok,t143771_ok]
  decide +kernel
def t104728 : CertTree := (.branch false t143762 [(1,t143763),(3,t143764),(4,t143765),(7,t143766)])
theorem t104728_ok : checkTreeNode 12 85 11 [1,0,6,0,0,4,9,0,3,5,2] [] [] t104728 = true := by
  dsimp only [t104728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143762_ok,t143763_ok,t143764_ok,t143765_ok,t143766_ok]
  decide +kernel
def t104727 : CertTree := (.branch false t143757 [(1,t143758),(3,t143759),(6,t143760),(7,t143761)])
theorem t104727_ok : checkTreeNode 12 85 11 [1,0,6,0,9,4,0,0,3,5,2] [] [] t104727 = true := by
  dsimp only [t104727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143757_ok,t143758_ok,t143759_ok,t143760_ok,t143761_ok]
  decide +kernel
def t104726 : CertTree := (.branch false t143752 [(1,t143753),(4,t143754),(6,t143755),(7,t143756)])
theorem t104726_ok : checkTreeNode 12 85 11 [1,0,6,9,0,4,0,0,3,5,2] [] [] t104726 = true := by
  dsimp only [t104726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143752_ok,t143753_ok,t143754_ok,t143755_ok,t143756_ok]
  decide +kernel
def t104725 : CertTree := (.branch false t143748 [(2,t143749),(4,t143750),(7,t143751)])
theorem t104725_ok : checkTreeNode 12 85 11 [1,7,0,6,0,4,5,0,3,10,2] [] [] t104725 = true := by
  dsimp only [t104725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143748_ok,t143749_ok,t143750_ok,t143751_ok]
  decide +kernel
def t104724 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t104724_ok : checkTreeNode 12 85 11 [1,7,0,6,0,4,5,10,3,0,2] [] [] t104724 = true := by
  decide +kernel
def t104723 : CertTree := (.dual 10006 [(541,p 0xb96a4972d071683094144a083c718838c2),(270,p 0x2e5a924c941c420c2c418820c2)] [])
theorem t104723_ok : checkTreeNode 12 85 11 [1,7,0,6,10,4,5,0,3,0,2] [] [] t104723 = true := by
  decide +kernel
def t104722 : CertTree := (.branch false t143744 [(4,t143745),(7,t143746),(9,t143747)])
theorem t104722_ok : checkTreeNode 12 85 11 [1,7,10,6,0,4,5,0,3,0,2] [] [] t104722 = true := by
  dsimp only [t104722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143744_ok,t143745_ok,t143746_ok,t143747_ok]
  decide +kernel
def t104721 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t104721_ok : checkTreeNode 12 85 11 [1,7,0,6,0,4,5,0,3,0,2] [10] [] t104721 = true := by
  decide +kernel
def t104720 : CertTree := (.conflictDup 1 3 8 10)
theorem t104720_ok : checkTreeNode 12 85 11 [1,7,6,0,0,4,5,0,3,10,2] [] [] t104720 = true := by
  decide +kernel
def t104719 : CertTree := (.conflictDup 1 3 7 9)
theorem t104719_ok : checkTreeNode 12 85 11 [1,7,6,0,0,4,5,10,3,0,2] [] [] t104719 = true := by
  decide +kernel
def t104718 : CertTree := (.conflictDup 0 3 4 6)
theorem t104718_ok : checkTreeNode 12 85 11 [1,7,6,0,10,4,5,0,3,0,2] [] [] t104718 = true := by
  decide +kernel
def t104717 : CertTree := (.dual 16 [(2,p 0x172d49264a0e21061e3148),(1,p 0x172d49264a0e21061e2948),(1,p 0xb96a488420314a)] [])
theorem t104717_ok : checkTreeNode 12 85 11 [1,7,6,10,0,4,5,0,3,0,2] [] [] t104717 = true := by
  decide +kernel
def t104716 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t104716_ok : checkTreeNode 12 85 11 [1,7,6,0,0,4,5,0,3,0,2] [10] [] t104716 = true := by
  decide +kernel
def t104715 : CertTree := (.conflictDup 4 6 9 11)
theorem t104715_ok : checkTreeNode 12 85 11 [1,6,0,0,8,4,5,0,3,10,2] [] [] t104715 = true := by
  decide +kernel
def t104714 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t104714_ok : checkTreeNode 12 85 11 [1,6,0,0,8,4,5,10,3,0,2] [] [] t104714 = true := by
  decide +kernel
def t104713 : CertTree := (.branch false t143740 [(2,t143741),(7,t143742),(9,t143743)])
theorem t104713_ok : checkTreeNode 12 85 11 [1,6,0,10,8,4,5,0,3,0,2] [] [] t104713 = true := by
  dsimp only [t104713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143740_ok,t143741_ok,t143742_ok,t143743_ok]
  decide +kernel
def t104712 : CertTree := (.conflictDup 0 3 4 7)
theorem t104712_ok : checkTreeNode 12 85 11 [1,6,10,0,8,4,5,0,3,0,2] [] [] t104712 = true := by
  decide +kernel
def t104711 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t104711_ok : checkTreeNode 12 85 11 [1,6,0,0,8,4,5,0,3,0,2] [10] [] t104711 = true := by
  decide +kernel
def t104710 : CertTree := (.branch false t143736 [(2,t143737),(4,t143738),(7,t143739)])
theorem t104710_ok : checkTreeNode 12 85 11 [1,6,0,8,0,4,5,0,3,10,2] [] [] t104710 = true := by
  dsimp only [t104710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143736_ok,t143737_ok,t143738_ok,t143739_ok]
  decide +kernel
def t104709 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t104709_ok : checkTreeNode 12 85 11 [1,6,0,8,0,4,5,10,3,0,2] [] [] t104709 = true := by
  decide +kernel
def t104708 : CertTree := (.branch false t143732 [(2,t143733),(7,t143734),(9,t143735)])
theorem t104708_ok : checkTreeNode 12 85 11 [1,6,0,8,10,4,5,0,3,0,2] [] [] t104708 = true := by
  dsimp only [t104708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143732_ok,t143733_ok,t143734_ok,t143735_ok]
  decide +kernel
def t104707 : CertTree := (.branch false t143728 [(4,t143729),(7,t143730),(9,t143731)])
theorem t104707_ok : checkTreeNode 12 85 11 [1,6,10,8,0,4,5,0,3,0,2] [] [] t104707 = true := by
  dsimp only [t104707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143728_ok,t143729_ok,t143730_ok,t143731_ok]
  decide +kernel
def t104706 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t104706_ok : checkTreeNode 12 85 11 [1,6,0,8,0,4,5,0,3,0,2] [10] [] t104706 = true := by
  decide +kernel
def t104705 : CertTree := (.conflictDup 0 3 8 11)
theorem t104705_ok : checkTreeNode 12 85 11 [1,6,8,0,0,4,5,0,3,10,2] [] [] t104705 = true := by
  decide +kernel
def t104704 : CertTree := (.conflictDup 0 3 6 8)
theorem t104704_ok : checkTreeNode 12 85 11 [1,6,8,0,0,4,5,10,3,0,2] [] [] t104704 = true := by
  decide +kernel
def t104703 : CertTree := (.conflictDup 1 3 4 6)
theorem t104703_ok : checkTreeNode 12 85 11 [1,6,8,0,10,4,5,0,3,0,2] [] [] t104703 = true := by
  decide +kernel
def t104702 : CertTree := (.branch false t143724 [(4,t143725),(7,t143726),(9,t143727)])
theorem t104702_ok : checkTreeNode 12 85 11 [1,6,8,10,0,4,5,0,3,0,2] [] [] t104702 = true := by
  dsimp only [t104702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143724_ok,t143725_ok,t143726_ok,t143727_ok]
  decide +kernel
def t104701 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t104701_ok : checkTreeNode 12 85 11 [1,6,8,0,0,4,5,0,3,0,2] [10] [] t104701 = true := by
  decide +kernel
def t66889 : CertTree := (.dual 10001 [(234,p 0x2e59cc3c72906922082),(351,p 0x2a39cc3c62905922082),(351,p 0x2639cc3c629058e1882),(204,p 0x2639cc3c629048e1882),(410,p 0x1e39cc34529048e1882),(146,p 0x1e39cc34529048a1082),(29,p 0x1e39cc34529038a1082),(1140,p 0xe738529438a1082)] [])
theorem t66889_ok : checkTreeNode 12 85 10 [1,0,0,6,0,4,0,9,3,5,2] [] [] t66889 = true := by
  decide +kernel
def t66888 : CertTree := (.dual 9999 [(714,p 0x5cb41c520c3c72906922082),(715,p 0x4a1034529048a1082),(714,p 0x10840529448a1082),(1428,p 0x529438a1082)] [])
theorem t66888_ok : checkTreeNode 12 85 10 [1,0,0,6,0,4,9,0,3,5,2] [] [] t66888 = true := by
  decide +kernel
def t66887 : CertTree := (.dual 2 [(1,p 0x133c739848a1082)] [])
theorem t66887_ok : checkTreeNode 12 85 10 [1,0,0,6,9,4,0,0,3,5,2] [] [] t66887 = true := by
  decide +kernel
def t66886 : CertTree := (.advance 8 11 t104729)
theorem t66886_ok : checkTreeNode 12 85 10 [1,0,9,6,0,4,0,0,3,5,2] [] [] t66886 = true := by
  dsimp only [t66886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104729_ok]
  decide +kernel
def t66885 : CertTree := (.conflictDup 0 2 8 11)
theorem t66885_ok : checkTreeNode 12 85 10 [1,9,0,6,0,4,0,0,3,5,2] [] [] t66885 = true := by
  decide +kernel
def t66884 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t66884_ok : checkTreeNode 12 85 10 [1,0,0,6,0,4,0,0,3,5,2] [9] [] t66884 = true := by
  decide +kernel
def t66883 : CertTree := (.dual 10000 [(234,p 0x2e59cc3cf1883122082),(351,p 0x2a39cc3cd1483122082),(351,p 0x2639cc3cd14830e1882),(204,p 0x2639cc3cd10830e1882),(410,p 0x1e39cc34b10830e1882),(146,p 0x1e39cc34b10830a1082),(29,p 0x78e730d14840a1082),(1140,p 0xe738b10840a1082)] [])
theorem t66883_ok : checkTreeNode 12 85 10 [1,0,6,0,0,4,0,9,3,5,2] [] [] t66883 = true := by
  decide +kernel
def t66882 : CertTree := (.advance 8 11 t104728)
theorem t66882_ok : checkTreeNode 12 85 10 [1,0,6,0,0,4,9,0,3,5,2] [] [] t66882 = true := by
  dsimp only [t66882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104728_ok]
  decide +kernel
def t66881 : CertTree := (.advance 8 11 t104727)
theorem t66881_ok : checkTreeNode 12 85 10 [1,0,6,0,9,4,0,0,3,5,2] [] [] t66881 = true := by
  dsimp only [t66881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104727_ok]
  decide +kernel
def t66880 : CertTree := (.advance 8 11 t104726)
theorem t66880_ok : checkTreeNode 12 85 10 [1,0,6,9,0,4,0,0,3,5,2] [] [] t66880 = true := by
  dsimp only [t66880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104726_ok]
  decide +kernel
def t66879 : CertTree := (.conflictDup 0 2 8 11)
theorem t66879_ok : checkTreeNode 12 85 10 [1,9,6,0,0,4,0,0,3,5,2] [] [] t66879 = true := by
  decide +kernel
def t66878 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t66878_ok : checkTreeNode 12 85 10 [1,0,6,0,0,4,0,0,3,5,2] [9] [] t66878 = true := by
  decide +kernel
def t66877 : CertTree := (.branch false t104721 [(2,t104722),(4,t104723),(7,t104724),(9,t104725)])
theorem t66877_ok : checkTreeNode 12 85 10 [1,7,0,6,0,4,5,0,3,0,2] [] [] t66877 = true := by
  dsimp only [t66877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104721_ok,t104722_ok,t104723_ok,t104724_ok,t104725_ok]
  decide +kernel
def t66876 : CertTree := (.branch false t104716 [(3,t104717),(4,t104718),(7,t104719),(9,t104720)])
theorem t66876_ok : checkTreeNode 12 85 10 [1,7,6,0,0,4,5,0,3,0,2] [] [] t66876 = true := by
  dsimp only [t66876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104716_ok,t104717_ok,t104718_ok,t104719_ok,t104720_ok]
  decide +kernel
def t66875 : CertTree := (.branch false t104711 [(2,t104712),(3,t104713),(7,t104714),(9,t104715)])
theorem t66875_ok : checkTreeNode 12 85 10 [1,6,0,0,8,4,5,0,3,0,2] [] [] t66875 = true := by
  dsimp only [t66875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104711_ok,t104712_ok,t104713_ok,t104714_ok,t104715_ok]
  decide +kernel
def t66874 : CertTree := (.branch false t104706 [(2,t104707),(4,t104708),(7,t104709),(9,t104710)])
theorem t66874_ok : checkTreeNode 12 85 10 [1,6,0,8,0,4,5,0,3,0,2] [] [] t66874 = true := by
  dsimp only [t66874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104706_ok,t104707_ok,t104708_ok,t104709_ok,t104710_ok]
  decide +kernel
def t66873 : CertTree := (.branch false t104701 [(3,t104702),(4,t104703),(7,t104704),(9,t104705)])
theorem t66873_ok : checkTreeNode 12 85 10 [1,6,8,0,0,4,5,0,3,0,2] [] [] t66873 = true := by
  dsimp only [t66873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104701_ok,t104702_ok,t104703_ok,t104704_ok,t104705_ok]
  decide +kernel
def t35978 : CertTree := (.branch false t66884 [(1,t66885),(2,t66886),(4,t66887),(6,t66888),(7,t66889)])
theorem t35978_ok : checkTreeNode 12 85 9 [1,0,0,6,0,4,0,0,3,5,2] [] [] t35978 = true := by
  dsimp only [t35978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66884_ok,t66885_ok,t66886_ok,t66887_ok,t66888_ok,t66889_ok]
  decide +kernel
def t35977 : CertTree := (.branch false t66878 [(1,t66879),(3,t66880),(4,t66881),(6,t66882),(7,t66883)])
theorem t35977_ok : checkTreeNode 12 85 9 [1,0,6,0,0,4,0,0,3,5,2] [] [] t35977 = true := by
  dsimp only [t35977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66878_ok,t66879_ok,t66880_ok,t66881_ok,t66882_ok,t66883_ok]
  decide +kernel
def t35976 : CertTree := (.conflictDup 2 4 8 11)
theorem t35976_ok : checkTreeNode 12 85 9 [1,0,7,6,0,4,5,0,3,8,2] [] [] t35976 = true := by
  decide +kernel
def t35975 : CertTree := (.conflictDup 2 4 6 8)
theorem t35975_ok : checkTreeNode 12 85 9 [1,0,7,6,0,4,5,8,3,0,2] [] [] t35975 = true := by
  decide +kernel
def t35974 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c2105162882),(1,p 0x172d492e4a0e2106122082),(2,p 0x172d492e420e2106122082),(3,p 0xb96a49121070e1882),(1,p 0x5a9421080a1082)] [])
theorem t35974_ok : checkTreeNode 12 85 9 [1,0,7,6,8,4,5,0,3,0,2] [] [] t35974 = true := by
  decide +kernel
def t35973 : CertTree := (.conflictDup 0 2 5 7)
theorem t35973_ok : checkTreeNode 12 85 9 [1,8,7,6,0,4,5,0,3,0,2] [] [] t35973 = true := by
  decide +kernel
def t35972 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394818a3162882),(1,p 0x172d492e4a0e21061e314814a3122082),(2,p 0xb96a497210710830f18a4122082),(3,p 0x5cb524890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t35972_ok : checkTreeNode 12 85 9 [1,0,7,6,0,4,5,0,3,0,2] [8] [] t35972 = true := by
  decide +kernel
def t35971 : CertTree := (.advance 5 7 t66877)
theorem t35971_ok : checkTreeNode 12 85 9 [1,7,0,6,0,4,5,0,3,0,2] [] [] t35971 = true := by
  dsimp only [t35971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66877_ok]
  decide +kernel
def t35970 : CertTree := (.conflictDup 2 4 8 11)
theorem t35970_ok : checkTreeNode 12 85 9 [1,0,6,7,0,4,5,0,3,8,2] [] [] t35970 = true := by
  decide +kernel
def t35969 : CertTree := (.conflictDup 2 4 6 8)
theorem t35969_ok : checkTreeNode 12 85 9 [1,0,6,7,0,4,5,8,3,0,2] [] [] t35969 = true := by
  decide +kernel
def t35968 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c2105162882),(1,p 0x172d492e4a0e2106122082),(2,p 0x172d492e420e2106122082),(3,p 0xb96a49121070e1882),(1,p 0x5a9421080a1082)] [])
theorem t35968_ok : checkTreeNode 12 85 9 [1,0,6,7,8,4,5,0,3,0,2] [] [] t35968 = true := by
  decide +kernel
def t35967 : CertTree := (.conflictDup 0 2 5 7)
theorem t35967_ok : checkTreeNode 12 85 9 [1,8,6,7,0,4,5,0,3,0,2] [] [] t35967 = true := by
  decide +kernel
def t35966 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394818a3162882),(1,p 0x172d492e4a0e21061e314814a3122082),(2,p 0xb96a497210710830f18a4122082),(3,p 0x5cb524890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t35966_ok : checkTreeNode 12 85 9 [1,0,6,7,0,4,5,0,3,0,2] [8] [] t35966 = true := by
  decide +kernel
def t35965 : CertTree := (.advance 5 7 t66876)
theorem t35965_ok : checkTreeNode 12 85 9 [1,7,6,0,0,4,5,0,3,0,2] [] [] t35965 = true := by
  dsimp only [t35965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66876_ok]
  decide +kernel
def t35964 : CertTree := (.dual 1 [(1,p 0x842059218c6)] [])
theorem t35964_ok : checkTreeNode 12 85 9 [1,6,0,0,0,4,5,0,3,8,2] [] [] t35964 = true := by
  decide +kernel
def t35963 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t35963_ok : checkTreeNode 12 85 9 [1,6,0,0,0,4,5,8,3,0,2] [] [] t35963 = true := by
  decide +kernel
def t35962 : CertTree := (.advance 5 7 t66875)
theorem t35962_ok : checkTreeNode 12 85 9 [1,6,0,0,8,4,5,0,3,0,2] [] [] t35962 = true := by
  dsimp only [t35962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66875_ok]
  decide +kernel
def t35961 : CertTree := (.advance 5 7 t66874)
theorem t35961_ok : checkTreeNode 12 85 9 [1,6,0,8,0,4,5,0,3,0,2] [] [] t35961 = true := by
  dsimp only [t35961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66874_ok]
  decide +kernel
def t35960 : CertTree := (.advance 5 7 t66873)
theorem t35960_ok : checkTreeNode 12 85 9 [1,6,8,0,0,4,5,0,3,0,2] [] [] t35960 = true := by
  dsimp only [t35960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66873_ok]
  decide +kernel
def t35959 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t35959_ok : checkTreeNode 12 85 9 [1,6,0,0,0,4,5,0,3,0,2] [8] [] t35959 = true := by
  decide +kernel
def t18274 : CertTree := (.advance 8 10 t35978)
theorem t18274_ok : checkTreeNode 12 85 8 [1,0,0,6,0,4,0,0,3,5,2] [] [] t18274 = true := by
  dsimp only [t18274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35978_ok]
  decide +kernel
def t18273 : CertTree := (.advance 8 10 t35977)
theorem t18273_ok : checkTreeNode 12 85 8 [1,0,6,0,0,4,0,0,3,5,2] [] [] t18273 = true := by
  dsimp only [t18273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35977_ok]
  decide +kernel
def t18272 : CertTree := (.conflictDup 4 6 8 10)
theorem t18272_ok : checkTreeNode 12 85 8 [1,0,0,0,6,4,0,5,3,7,2] [] [] t18272 = true := by
  decide +kernel
def t18271 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d471e6962882),(1,p 0x2e5a922d481a5922082),(2,p 0x2e5a922d481a4922082),(3,p 0x172d491638e1882),(1,p 0x5a9410840a1082)] [])
theorem t18271_ok : checkTreeNode 12 85 8 [1,0,0,0,6,4,7,5,3,0,2] [] [] t18271 = true := by
  decide +kernel
def t18270 : CertTree := (.dual 10004 [(108,p 0x172d4916a4172ce614728939069a3082),(1021,p 0xb96a48b52099273083946922082),(538,p 0xb96a48a52038a1082)] [])
theorem t18270_ok : checkTreeNode 12 85 8 [1,0,0,7,6,4,0,5,3,0,2] [] [] t18270 = true := by
  decide +kernel
def t18269 : CertTree := (.dual 10002 [(1087,p 0x172d4916a41324e610728d1883122082),(435,p 0xb96a48b52088e730b10830e1882),(435,p 0x2d4a0e1882)] [])
theorem t18269_ok : checkTreeNode 12 85 8 [1,0,7,0,6,4,0,5,3,0,2] [] [] t18269 = true := by
  decide +kernel
def t18268 : CertTree := (.conflictDup 0 2 7 9)
theorem t18268_ok : checkTreeNode 12 85 8 [1,7,0,0,6,4,0,5,3,0,2] [] [] t18268 = true := by
  decide +kernel
def t18267 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc20e51e6962882),(1,p 0x2e5a922d482641cc1ce51a5922082),(2,p 0x2e5a922d482241cc1ce51a4922082),(3,p 0xb96a4911ce61638e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t18267_ok : checkTreeNode 12 85 8 [1,0,0,0,6,4,0,5,3,0,2] [7] [] t18267 = true := by
  decide +kernel
def t18266 : CertTree := (.conflictDup 5 7 9 11)
theorem t18266_ok : checkTreeNode 12 85 8 [1,0,0,6,0,4,5,0,3,7,2] [] [] t18266 = true := by
  decide +kernel
def t18265 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t18265_ok : checkTreeNode 12 85 8 [1,0,0,6,0,4,5,7,3,0,2] [] [] t18265 = true := by
  decide +kernel
def t18264 : CertTree := (.dual 10000 [(833,p 0xb96a4972d071283084146962882),(834,p 0xb96a48842048a1082)] [])
theorem t18264_ok : checkTreeNode 12 85 8 [1,0,0,6,7,4,5,0,3,0,2] [] [] t18264 = true := by
  decide +kernel
def t18263 : CertTree := (.branch false t35972 [(1,t35973),(4,t35974),(7,t35975),(9,t35976)])
theorem t18263_ok : checkTreeNode 12 85 8 [1,0,7,6,0,4,5,0,3,0,2] [] [] t18263 = true := by
  dsimp only [t18263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35972_ok,t35973_ok,t35974_ok,t35975_ok,t35976_ok]
  decide +kernel
def t18262 : CertTree := (.advance 0 2 t35971)
theorem t18262_ok : checkTreeNode 12 85 8 [1,7,0,6,0,4,5,0,3,0,2] [] [] t18262 = true := by
  dsimp only [t18262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35971_ok]
  decide +kernel
def t18261 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t18261_ok : checkTreeNode 12 85 8 [1,0,0,6,0,4,5,0,3,0,2] [7] [] t18261 = true := by
  decide +kernel
def t18260 : CertTree := (.conflictDup 5 7 9 11)
theorem t18260_ok : checkTreeNode 12 85 8 [1,0,6,0,0,4,5,0,3,7,2] [] [] t18260 = true := by
  decide +kernel
def t18259 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t18259_ok : checkTreeNode 12 85 8 [1,0,6,0,0,4,5,7,3,0,2] [] [] t18259 = true := by
  decide +kernel
def t18258 : CertTree := (.dual 50 [(1,p 0x172d492e5a0e2d0612828f1c831a3082),(1,p 0x172d492e5a0e250612828f1c83162882),(8,p 0x5cb524990838b10830e1882)] [])
theorem t18258_ok : checkTreeNode 12 85 8 [1,0,6,0,7,4,5,0,3,0,2] [] [] t18258 = true := by
  decide +kernel
def t18257 : CertTree := (.branch false t35966 [(1,t35967),(4,t35968),(7,t35969),(9,t35970)])
theorem t18257_ok : checkTreeNode 12 85 8 [1,0,6,7,0,4,5,0,3,0,2] [] [] t18257 = true := by
  dsimp only [t18257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35966_ok,t35967_ok,t35968_ok,t35969_ok,t35970_ok]
  decide +kernel
def t18256 : CertTree := (.advance 0 2 t35965)
theorem t18256_ok : checkTreeNode 12 85 8 [1,7,6,0,0,4,5,0,3,0,2] [] [] t18256 = true := by
  dsimp only [t18256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35965_ok]
  decide +kernel
def t18255 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t18255_ok : checkTreeNode 12 85 8 [1,0,6,0,0,4,5,0,3,0,2] [7] [] t18255 = true := by
  decide +kernel
def t18254 : CertTree := (.branch false t35959 [(2,t35960),(3,t35961),(4,t35962),(7,t35963),(9,t35964)])
theorem t18254_ok : checkTreeNode 12 85 8 [1,6,0,0,0,4,5,0,3,0,2] [] [] t18254 = true := by
  dsimp only [t18254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35959_ok,t35960_ok,t35961_ok,t35962_ok,t35963_ok,t35964_ok]
  decide +kernel
def t8567 : CertTree := (.dual 10002 [(76,p 0x5cb3989a26922082),(833,p 0x4c839879a5922082),(303,p 0x44739869a48e1882),(682,p 0x44739869638e1882),(303,p 0x44739869638a1082)] [])
theorem t8567_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,0,6,3,5,2] [] [] t8567 = true := by
  decide +kernel
def t8566 : CertTree := (.conflictDup 5 7 8 11)
theorem t8566_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,6,0,3,5,2] [] [] t8566 = true := by
  decide +kernel
def t8565 : CertTree := (.conflictDup 4 6 8 11)
theorem t8565_ok : checkTreeNode 12 85 7 [1,0,0,0,6,4,0,0,3,5,2] [] [] t8565 = true := by
  decide +kernel
def t8564 : CertTree := (.advance 9 11 t18274)
theorem t8564_ok : checkTreeNode 12 85 7 [1,0,0,6,0,4,0,0,3,5,2] [] [] t8564 = true := by
  dsimp only [t8564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18274_ok]
  decide +kernel
def t8563 : CertTree := (.advance 9 11 t18273)
theorem t8563_ok : checkTreeNode 12 85 7 [1,0,6,0,0,4,0,0,3,5,2] [] [] t8563 = true := by
  dsimp only [t8563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18273_ok]
  decide +kernel
def t8562 : CertTree := (.conflictDup 0 2 9 11)
theorem t8562_ok : checkTreeNode 12 85 7 [1,6,0,0,0,4,0,0,3,5,2] [] [] t8562 = true := by
  decide +kernel
def t8561 : CertTree := (.dual 48 [(2,p 0x175c939889e6962882),(1,p 0x174c839879a5922082),(2,p 0x1744839879a4922082),(3,p 0x1144739869638e1882),(1,p 0x88e738b10840a1082)] [])
theorem t8561_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,0,0,3,5,2] [6] [] t8561 = true := by
  decide +kernel
def t8560 : CertTree := (.conflictDup 7 9 9 11)
theorem t8560_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,0,5,3,6,2] [] [] t8560 = true := by
  decide +kernel
def t8559 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c89e6962882),(1,p 0xb96a48b52079a5922082),(2,p 0xb96a48b52079a4922082),(3,p 0x5cb52469638e1882),(1,p 0x16a50b10840a1082)] [])
theorem t8559_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,6,5,3,0,2] [] [] t8559 = true := by
  decide +kernel
def t8558 : CertTree := (.branch false t18267 [(1,t18268),(2,t18269),(3,t18270),(6,t18271),(9,t18272)])
theorem t8558_ok : checkTreeNode 12 85 7 [1,0,0,0,6,4,0,5,3,0,2] [] [] t8558 = true := by
  dsimp only [t8558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18267_ok,t18268_ok,t18269_ok,t18270_ok,t18271_ok,t18272_ok]
  decide +kernel
def t8557 : CertTree := (.dual 10005 [(34,p 0x2e5a922d482e59cc4c929069a3082),(1208,p 0x2e5a922d482649cc3c62905922082),(134,p 0x2e5a922d482641cc3c62905922082),(201,p 0xb96a48a52039ce34629038a1082),(604,p 0x529414a50a1082)] [])
theorem t8557_ok : checkTreeNode 12 85 7 [1,0,0,6,0,4,0,5,3,0,2] [] [] t8557 = true := by
  decide +kernel
def t8556 : CertTree := (.dual 10000 [(769,p 0x2e5a922d482649cc44d1883122082),(385,p 0x2e5a922d482649cc3cd1483122082),(384,p 0x2e5a922d482239cc34910830e1882),(385,p 0x16a50d10840e1882)] [])
theorem t8556_ok : checkTreeNode 12 85 7 [1,0,6,0,0,4,0,5,3,0,2] [] [] t8556 = true := by
  decide +kernel
def t8555 : CertTree := (.dual 10002 [(833,p 0x2e5a922d482649cc3cd2c418820c2),(417,p 0x2e5a922d482641cc34d24418820c2),(417,p 0x2e5a922d482641cc34d24318818c2),(1666,p 0x294a)] [])
theorem t8555_ok : checkTreeNode 12 85 7 [1,6,0,0,0,4,0,5,3,0,2] [] [] t8555 = true := by
  decide +kernel
def t8554 : CertTree := (.dual 48 [(2,p 0x5cb5245a905c939889e6962882),(1,p 0x5cb5245a904c839879a5922082),(2,p 0x5cb5245a9044839879a4922082),(3,p 0x2e5a9244739869638e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t8554_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,0,5,3,0,2] [6] [] t8554 = true := by
  decide +kernel
def t8553 : CertTree := (.conflictDup 5 7 8 10)
theorem t8553_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,5,0,3,6,2] [] [] t8553 = true := by
  decide +kernel
def t8552 : CertTree := (.conflictDup 5 7 7 9)
theorem t8552_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,5,6,3,0,2] [] [] t8552 = true := by
  decide +kernel
def t8551 : CertTree := (.dual 10006 [(417,p 0x2e5a925cb41c5a0c2d052679e3882),(1250,p 0x2e5a9225081638e1882)] [])
theorem t8551_ok : checkTreeNode 12 85 7 [1,0,0,0,6,4,5,0,3,0,2] [] [] t8551 = true := by
  decide +kernel
def t8550 : CertTree := (.branch false t18261 [(1,t18262),(2,t18263),(4,t18264),(7,t18265),(9,t18266)])
theorem t8550_ok : checkTreeNode 12 85 7 [1,0,0,6,0,4,5,0,3,0,2] [] [] t8550 = true := by
  dsimp only [t8550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18261_ok,t18262_ok,t18263_ok,t18264_ok,t18265_ok,t18266_ok]
  decide +kernel
def t8549 : CertTree := (.branch false t18255 [(1,t18256),(3,t18257),(4,t18258),(7,t18259),(9,t18260)])
theorem t8549_ok : checkTreeNode 12 85 7 [1,0,6,0,0,4,5,0,3,0,2] [] [] t8549 = true := by
  dsimp only [t8549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18255_ok,t18256_ok,t18257_ok,t18258_ok,t18259_ok,t18260_ok]
  decide +kernel
def t8548 : CertTree := (.advance 0 2 t18254)
theorem t8548_ok : checkTreeNode 12 85 7 [1,6,0,0,0,4,5,0,3,0,2] [] [] t8548 = true := by
  dsimp only [t8548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18254_ok]
  decide +kernel
def t8547 : CertTree := (.dual 48 [(2,p 0x5cb524b96838941889e6962882),(1,p 0x5cb524b92838841879a5922082),(2,p 0x5cb524b90838841879a4922082),(3,p 0x2e5a9244841c69638e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t8547_ok : checkTreeNode 12 85 7 [1,0,0,0,0,4,5,0,3,0,2] [6] [] t8547 = true := by
  decide +kernel
def t3214 : CertTree := (.dual 48 [(2,p 0xb96a4972d072689e6962882),(1,p 0xb96a49725072279a5922082),(2,p 0xb96a49721072279a4922082),(3,p 0xb96a49121071e69638e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t3214_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,4,0,3,0,2] [5] [] t3214 = true := by
  decide +kernel
def t3213 : CertTree := (.branch false t8561 [(1,t8562),(2,t8563),(3,t8564),(4,t8565),(6,t8566),(7,t8567)])
theorem t3213_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,0,0,3,5,2] [] [] t3213 = true := by
  dsimp only [t3213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8561_ok,t8562_ok,t8563_ok,t8564_ok,t8565_ok,t8566_ok,t8567_ok]
  decide +kernel
def t3212 : CertTree := (.branch false t8554 [(1,t8555),(2,t8556),(3,t8557),(4,t8558),(6,t8559),(9,t8560)])
theorem t3212_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,0,5,3,0,2] [] [] t3212 = true := by
  dsimp only [t3212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8554_ok,t8555_ok,t8556_ok,t8557_ok,t8558_ok,t8559_ok,t8560_ok]
  decide +kernel
def t3211 : CertTree := (.branch false t8547 [(1,t8548),(2,t8549),(3,t8550),(4,t8551),(7,t8552),(9,t8553)])
theorem t3211_ok : checkTreeNode 12 85 6 [1,0,0,0,0,4,5,0,3,0,2] [] [] t3211 = true := by
  dsimp only [t3211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8547_ok,t8548_ok,t8549_ok,t8550_ok,t8551_ok,t8552_ok,t8553_ok]
  decide +kernel
end Pure12L85
