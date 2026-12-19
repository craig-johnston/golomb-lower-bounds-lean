import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228717 : CertTree := (.conflictDup 3 6 7 9)
theorem t228717_ok : checkTreeNode 11 72 17 [1,5,8,4,16,2,9,15,7,3] [] [] t228717 = true := by
  decide +kernel
def t228716 : CertTree := (.dual 6 [(1,p 0x3c62902946)] [])
theorem t228716_ok : checkTreeNode 11 72 17 [1,5,8,4,0,2,9,15,7,3] [16] [] t228716 = true := by
  decide +kernel
def t226257 : CertTree := (.branch false t228716 [(4,t228717)])
theorem t226257_ok : checkTreeNode 11 72 16 [1,5,8,4,0,2,9,15,7,3] [] [] t226257 = true := by
  dsimp only [t226257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228716_ok,t228717_ok]
  decide +kernel
def t226256 : CertTree := (.conflictDup 1 4 4 6)
theorem t226256_ok : checkTreeNode 11 72 16 [1,5,8,4,15,2,9,0,7,3] [] [] t226256 = true := by
  decide +kernel
def t226255 : CertTree := (.dual 11 [(1,p 0x2a520e25061e3148),(3,p 0x8420314a)] [])
theorem t226255_ok : checkTreeNode 11 72 16 [1,5,8,4,0,2,9,0,7,3] [15] [] t226255 = true := by
  decide +kernel
def t226254 : CertTree := (.conflictDup 1 4 7 10)
theorem t226254_ok : checkTreeNode 11 72 16 [1,5,15,4,10,2,7,13,8,3] [] [] t226254 = true := by
  decide +kernel
def t226253 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t226253_ok : checkTreeNode 11 72 16 [1,5,0,4,10,2,7,13,8,3] [15] [] t226253 = true := by
  decide +kernel
def t221301 : CertTree := (.branch false t226255 [(4,t226256),(7,t226257)])
theorem t221301_ok : checkTreeNode 11 72 15 [1,5,8,4,0,2,9,0,7,3] [] [] t221301 = true := by
  dsimp only [t221301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226255_ok,t226256_ok,t226257_ok]
  decide +kernel
def t221300 : CertTree := (.branch false t226253 [(2,t226254)])
theorem t221300_ok : checkTreeNode 11 72 15 [1,5,0,4,10,2,7,13,8,3] [] [] t221300 = true := by
  dsimp only [t221300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226253_ok,t226254_ok]
  decide +kernel
def t209908 : CertTree := (.conflictDup 4 6 6 8)
theorem t209908_ok : checkTreeNode 11 72 14 [1,7,0,4,13,2,10,5,6,3] [] [] t209908 = true := by
  decide +kernel
def t209907 : CertTree := (.conflictDup 1 4 6 10)
theorem t209907_ok : checkTreeNode 11 72 14 [1,7,13,4,0,2,10,5,6,3] [] [] t209907 = true := by
  decide +kernel
def t209906 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t209906_ok : checkTreeNode 11 72 14 [1,7,0,4,0,2,10,5,6,3] [13] [] t209906 = true := by
  decide +kernel
def t209905 : CertTree := (.conflictDup 1 4 7 10)
theorem t209905_ok : checkTreeNode 11 72 14 [1,10,8,4,0,2,5,13,6,3] [] [] t209905 = true := by
  decide +kernel
def t209904 : CertTree := (.conflictDup 0 3 3 6)
theorem t209904_ok : checkTreeNode 11 72 14 [1,10,8,4,13,2,5,0,6,3] [] [] t209904 = true := by
  decide +kernel
def t209903 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t209903_ok : checkTreeNode 11 72 14 [1,10,8,4,0,2,5,0,6,3] [13] [] t209903 = true := by
  decide +kernel
def t209902 : CertTree := (.conflictDup 1 4 7 9)
theorem t209902_ok : checkTreeNode 11 72 14 [1,11,5,4,0,2,6,13,7,3] [] [] t209902 = true := by
  decide +kernel
def t209901 : CertTree := (.conflictDup 0 4 4 7)
theorem t209901_ok : checkTreeNode 11 72 14 [1,11,5,4,13,2,6,0,7,3] [] [] t209901 = true := by
  decide +kernel
def t209900 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t209900_ok : checkTreeNode 11 72 14 [1,11,5,4,0,2,6,0,7,3] [13] [] t209900 = true := by
  decide +kernel
def t209899 : CertTree := (.advance 0 3 t221301)
theorem t209899_ok : checkTreeNode 11 72 14 [1,5,8,4,0,2,9,0,7,3] [] [] t209899 = true := by
  dsimp only [t209899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221301_ok]
  decide +kernel
def t209898 : CertTree := (.conflictDup 6 8 8 10)
theorem t209898_ok : checkTreeNode 11 72 14 [1,5,0,4,8,2,9,7,13,3] [] [] t209898 = true := by
  decide +kernel
def t209897 : CertTree := (.conflictDup 1 3 5 8)
theorem t209897_ok : checkTreeNode 11 72 14 [1,5,13,4,8,2,9,7,0,3] [] [] t209897 = true := by
  decide +kernel
def t209896 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t209896_ok : checkTreeNode 11 72 14 [1,5,0,4,8,2,9,7,0,3] [13] [] t209896 = true := by
  decide +kernel
def t209895 : CertTree := (.advance 3 5 t221300)
theorem t209895_ok : checkTreeNode 11 72 14 [1,5,0,4,10,2,7,13,8,3] [] [] t209895 = true := by
  dsimp only [t209895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221300_ok]
  decide +kernel
def t209894 : CertTree := (.conflictDup 0 3 4 7)
theorem t209894_ok : checkTreeNode 11 72 14 [1,5,13,4,10,2,7,0,8,3] [] [] t209894 = true := by
  decide +kernel
def t209893 : CertTree := (.dual 13 [(1,p 0x15290714830941442083c618830c2)] [])
theorem t209893_ok : checkTreeNode 11 72 14 [1,5,0,4,10,2,7,0,8,3] [13] [] t209893 = true := by
  decide +kernel
def t187793 : CertTree := (.branch false t209906 [(2,t209907),(4,t209908)])
theorem t187793_ok : checkTreeNode 11 72 13 [1,7,0,4,0,2,10,5,6,3] [] [] t187793 = true := by
  dsimp only [t187793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209906_ok,t209907_ok,t209908_ok]
  decide +kernel
def t187792 : CertTree := (.branch false t209903 [(4,t209904),(7,t209905)])
theorem t187792_ok : checkTreeNode 11 72 13 [1,10,8,4,0,2,5,0,6,3] [] [] t187792 = true := by
  dsimp only [t187792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209903_ok,t209904_ok,t209905_ok]
  decide +kernel
def t187791 : CertTree := (.conflictDup 2 5 7 10)
theorem t187791_ok : checkTreeNode 11 72 13 [1,0,5,4,12,2,6,11,7,3] [] [] t187791 = true := by
  decide +kernel
def t187790 : CertTree := (.conflictDup 1 4 7 10)
theorem t187790_ok : checkTreeNode 11 72 13 [1,12,5,4,0,2,6,11,7,3] [] [] t187790 = true := by
  decide +kernel
def t187789 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t187789_ok : checkTreeNode 11 72 13 [1,0,5,4,0,2,6,11,7,3] [12] [] t187789 = true := by
  decide +kernel
def t187788 : CertTree := (.branch false t209900 [(4,t209901),(7,t209902)])
theorem t187788_ok : checkTreeNode 11 72 13 [1,11,5,4,0,2,6,0,7,3] [] [] t187788 = true := by
  dsimp only [t187788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209900_ok,t209901_ok,t209902_ok]
  decide +kernel
def t187787 : CertTree := (.conflictDup 3 6 7 10)
theorem t187787_ok : checkTreeNode 11 72 13 [1,5,0,4,12,2,9,8,7,3] [] [] t187787 = true := by
  decide +kernel
def t187786 : CertTree := (.conflictDup 0 3 7 10)
theorem t187786_ok : checkTreeNode 11 72 13 [1,5,12,4,0,2,9,8,7,3] [] [] t187786 = true := by
  decide +kernel
def t187785 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t187785_ok : checkTreeNode 11 72 13 [1,5,0,4,0,2,9,8,7,3] [12] [] t187785 = true := by
  decide +kernel
def t187784 : CertTree := (.advance 1 3 t209899)
theorem t187784_ok : checkTreeNode 11 72 13 [1,5,8,4,0,2,9,0,7,3] [] [] t187784 = true := by
  dsimp only [t187784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209899_ok]
  decide +kernel
def t187783 : CertTree := (.branch false t209896 [(2,t209897),(8,t209898)])
theorem t187783_ok : checkTreeNode 11 72 13 [1,5,0,4,8,2,9,7,0,3] [] [] t187783 = true := by
  dsimp only [t187783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209896_ok,t209897_ok,t209898_ok]
  decide +kernel
def t187782 : CertTree := (.conflictDup 4 7 7 10)
theorem t187782_ok : checkTreeNode 11 72 13 [1,5,0,4,12,2,7,10,8,3] [] [] t187782 = true := by
  decide +kernel
def t187781 : CertTree := (.conflictDup 1 4 7 10)
theorem t187781_ok : checkTreeNode 11 72 13 [1,5,12,4,0,2,7,10,8,3] [] [] t187781 = true := by
  decide +kernel
def t187780 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t187780_ok : checkTreeNode 11 72 13 [1,5,0,4,0,2,7,10,8,3] [12] [] t187780 = true := by
  decide +kernel
def t187779 : CertTree := (.branch false t209893 [(2,t209894),(7,t209895)])
theorem t187779_ok : checkTreeNode 11 72 13 [1,5,0,4,10,2,7,0,8,3] [] [] t187779 = true := by
  dsimp only [t187779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209893_ok,t209894_ok,t209895_ok]
  decide +kernel
def t187778 : CertTree := (.conflictDup 0 4 7 9)
theorem t187778_ok : checkTreeNode 11 72 13 [1,5,10,4,0,2,7,12,8,3] [] [] t187778 = true := by
  decide +kernel
def t187777 : CertTree := (.conflictDup 2 4 4 6)
theorem t187777_ok : checkTreeNode 11 72 13 [1,5,10,4,12,2,7,0,8,3] [] [] t187777 = true := by
  decide +kernel
def t187776 : CertTree := (.dual 5 [(1,p 0x2a420e21061e3148)] [])
theorem t187776_ok : checkTreeNode 11 72 13 [1,5,10,4,0,2,7,0,8,3] [12] [] t187776 = true := by
  decide +kernel
def t156917 : CertTree := (.advance 5 7 t187793)
theorem t156917_ok : checkTreeNode 11 72 12 [1,7,0,4,0,2,10,5,6,3] [] [] t156917 = true := by
  dsimp only [t156917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187793_ok]
  decide +kernel
def t156916 : CertTree := (.conflictDup 3 6 7 10)
theorem t156916_ok : checkTreeNode 11 72 12 [1,6,0,4,11,2,8,5,9,3] [] [] t156916 = true := by
  decide +kernel
def t156915 : CertTree := (.conflictDup 1 3 7 10)
theorem t156915_ok : checkTreeNode 11 72 12 [1,6,11,4,0,2,8,5,9,3] [] [] t156915 = true := by
  decide +kernel
def t156914 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t156914_ok : checkTreeNode 11 72 12 [1,6,0,4,0,2,8,5,9,3] [11] [] t156914 = true := by
  decide +kernel
def t156913 : CertTree := (.advance 2 4 t187792)
theorem t156913_ok : checkTreeNode 11 72 12 [1,10,8,4,0,2,5,0,6,3] [] [] t156913 = true := by
  dsimp only [t156913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187792_ok]
  decide +kernel
def t156912 : CertTree := (.conflictDup 1 3 8 10)
theorem t156912_ok : checkTreeNode 11 72 12 [1,8,6,4,0,2,5,0,11,3] [] [] t156912 = true := by
  decide +kernel
def t156911 : CertTree := (.conflictDup 1 4 5 8)
theorem t156911_ok : checkTreeNode 11 72 12 [1,8,6,4,0,2,5,11,0,3] [] [] t156911 = true := by
  decide +kernel
def t156910 : CertTree := (.conflictDup 1 4 4 7)
theorem t156910_ok : checkTreeNode 11 72 12 [1,8,6,4,11,2,5,0,0,3] [] [] t156910 = true := by
  decide +kernel
def t156909 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t156909_ok : checkTreeNode 11 72 12 [1,8,6,4,0,2,5,0,0,3] [11] [] t156909 = true := by
  decide +kernel
def t156908 : CertTree := (.branch false t187789 [(1,t187790),(4,t187791)])
theorem t156908_ok : checkTreeNode 11 72 12 [1,0,5,4,0,2,6,11,7,3] [] [] t156908 = true := by
  dsimp only [t156908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187789_ok,t187790_ok,t187791_ok]
  decide +kernel
def t156907 : CertTree := (.dual 7 [(1,p 0x2a520e2106162082)] [])
theorem t156907_ok : checkTreeNode 11 72 12 [1,0,5,4,11,2,6,0,7,3] [] [] t156907 = true := by
  decide +kernel
def t156906 : CertTree := (.advance 0 2 t187788)
theorem t156906_ok : checkTreeNode 11 72 12 [1,11,5,4,0,2,6,0,7,3] [] [] t156906 = true := by
  dsimp only [t156906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187788_ok]
  decide +kernel
def t156905 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t156905_ok : checkTreeNode 11 72 12 [1,0,5,4,0,2,6,0,7,3] [11] [] t156905 = true := by
  decide +kernel
def t156904 : CertTree := (.branch false t187785 [(2,t187786),(4,t187787)])
theorem t156904_ok : checkTreeNode 11 72 12 [1,5,0,4,0,2,9,8,7,3] [] [] t156904 = true := by
  dsimp only [t156904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187785_ok,t187786_ok,t187787_ok]
  decide +kernel
def t156903 : CertTree := (.conflictDup 1 3 5 7)
theorem t156903_ok : checkTreeNode 11 72 12 [1,5,8,4,0,2,11,9,7,3] [] [] t156903 = true := by
  decide +kernel
def t156902 : CertTree := (.conflictDup 1 3 4 6)
theorem t156902_ok : checkTreeNode 11 72 12 [1,5,8,4,11,2,0,9,7,3] [] [] t156902 = true := by
  decide +kernel
def t156901 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t156901_ok : checkTreeNode 11 72 12 [1,5,8,4,0,2,0,9,7,3] [11] [] t156901 = true := by
  decide +kernel
def t156900 : CertTree := (.advance 2 4 t187784)
theorem t156900_ok : checkTreeNode 11 72 12 [1,5,8,4,0,2,9,0,7,3] [] [] t156900 = true := by
  dsimp only [t156900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187784_ok]
  decide +kernel
def t156899 : CertTree := (.conflictDup 3 5 6 8)
theorem t156899_ok : checkTreeNode 11 72 12 [1,5,0,4,11,2,8,7,9,3] [] [] t156899 = true := by
  decide +kernel
def t156898 : CertTree := (.conflictDup 1 3 7 9)
theorem t156898_ok : checkTreeNode 11 72 12 [1,5,11,4,0,2,8,7,9,3] [] [] t156898 = true := by
  decide +kernel
def t156897 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t156897_ok : checkTreeNode 11 72 12 [1,5,0,4,0,2,8,7,9,3] [11] [] t156897 = true := by
  decide +kernel
def t156896 : CertTree := (.advance 3 5 t187783)
theorem t156896_ok : checkTreeNode 11 72 12 [1,5,0,4,8,2,9,7,0,3] [] [] t156896 = true := by
  dsimp only [t156896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187783_ok]
  decide +kernel
def t156895 : CertTree := (.branch false t187780 [(2,t187781),(4,t187782)])
theorem t156895_ok : checkTreeNode 11 72 12 [1,5,0,4,0,2,7,10,8,3] [] [] t156895 = true := by
  dsimp only [t156895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187780_ok,t187781_ok,t187782_ok]
  decide +kernel
def t156894 : CertTree := (.advance 4 6 t187779)
theorem t156894_ok : checkTreeNode 11 72 12 [1,5,0,4,10,2,7,0,8,3] [] [] t156894 = true := by
  dsimp only [t156894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187779_ok]
  decide +kernel
def t156893 : CertTree := (.branch false t187776 [(4,t187777),(7,t187778)])
theorem t156893_ok : checkTreeNode 11 72 12 [1,5,10,4,0,2,7,0,8,3] [] [] t156893 = true := by
  dsimp only [t156893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187776_ok,t187777_ok,t187778_ok]
  decide +kernel
def t156892 : CertTree := (.conflictDup 4 6 8 10)
theorem t156892_ok : checkTreeNode 11 72 12 [1,5,0,4,11,2,7,8,10,3] [] [] t156892 = true := by
  decide +kernel
def t156891 : CertTree := (.conflictDup 0 4 7 10)
theorem t156891_ok : checkTreeNode 11 72 12 [1,5,11,4,0,2,7,8,10,3] [] [] t156891 = true := by
  decide +kernel
def t156890 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t156890_ok : checkTreeNode 11 72 12 [1,5,0,4,0,2,7,8,10,3] [11] [] t156890 = true := by
  decide +kernel
def t156889 : CertTree := (.conflictDup 3 5 8 10)
theorem t156889_ok : checkTreeNode 11 72 12 [1,5,0,4,10,2,7,8,11,3] [] [] t156889 = true := by
  decide +kernel
def t156888 : CertTree := (.conflictDup 2 4 6 8)
theorem t156888_ok : checkTreeNode 11 72 12 [1,5,11,4,10,2,7,8,0,3] [] [] t156888 = true := by
  decide +kernel
def t156887 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t156887_ok : checkTreeNode 11 72 12 [1,5,0,4,10,2,7,8,0,3] [11] [] t156887 = true := by
  decide +kernel
def t156886 : CertTree := (.conflictDup 3 6 8 10)
theorem t156886_ok : checkTreeNode 11 72 12 [1,5,0,4,8,2,7,0,11,3] [] [] t156886 = true := by
  decide +kernel
def t156885 : CertTree := (.dual 9998 [(769,p 0x15292814938a4984a4a3c618830c2),(3077,p 0x4a52)] [])
theorem t156885_ok : checkTreeNode 11 72 12 [1,5,0,4,8,2,7,11,0,3] [] [] t156885 = true := by
  decide +kernel
def t156884 : CertTree := (.conflictDup 0 3 4 7)
theorem t156884_ok : checkTreeNode 11 72 12 [1,5,11,4,8,2,7,0,0,3] [] [] t156884 = true := by
  decide +kernel
def t156883 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t156883_ok : checkTreeNode 11 72 12 [1,5,0,4,8,2,7,0,0,3] [11] [] t156883 = true := by
  decide +kernel
def t119819 : CertTree := (.advance 7 9 t156917)
theorem t119819_ok : checkTreeNode 11 72 11 [1,7,0,4,0,2,10,5,6,3] [] [] t119819 = true := by
  dsimp only [t119819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156917_ok]
  decide +kernel
def t119818 : CertTree := (.conflictDup 3 5 7 10)
theorem t119818_ok : checkTreeNode 11 72 11 [1,7,0,4,10,2,0,5,6,3] [] [] t119818 = true := by
  decide +kernel
def t119817 : CertTree := (.conflictDup 2 4 7 10)
theorem t119817_ok : checkTreeNode 11 72 11 [1,7,10,4,0,2,0,5,6,3] [] [] t119817 = true := by
  decide +kernel
def t119816 : CertTree := (.dual 10001 [(435,p 0x1524e61e39482c418820c2),(869,p 0x1320e61a314824418820c2),(870,p 0x1e39cc34629020c6)] [])
theorem t119816_ok : checkTreeNode 11 72 11 [1,7,0,4,0,2,0,5,6,3] [10] [] t119816 = true := by
  decide +kernel
def t119815 : CertTree := (.branch false t156914 [(2,t156915),(4,t156916)])
theorem t119815_ok : checkTreeNode 11 72 11 [1,6,0,4,0,2,8,5,9,3] [] [] t119815 = true := by
  dsimp only [t119815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156914_ok,t156915_ok,t156916_ok]
  decide +kernel
def t119814 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(1,p 0xa1082)] [])
theorem t119814_ok : checkTreeNode 11 72 11 [1,0,8,4,0,2,5,10,6,3] [] [] t119814 = true := by
  decide +kernel
def t119813 : CertTree := (.conflictDup 2 4 4 6)
theorem t119813_ok : checkTreeNode 11 72 11 [1,0,8,4,10,2,5,0,6,3] [] [] t119813 = true := by
  decide +kernel
def t119812 : CertTree := (.advance 0 2 t156913)
theorem t119812_ok : checkTreeNode 11 72 11 [1,10,8,4,0,2,5,0,6,3] [] [] t119812 = true := by
  dsimp only [t119812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156913_ok]
  decide +kernel
def t119811 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t119811_ok : checkTreeNode 11 72 11 [1,0,8,4,0,2,5,0,6,3] [10] [] t119811 = true := by
  decide +kernel
def t119810 : CertTree := (.branch false t156909 [(4,t156910),(7,t156911),(8,t156912)])
theorem t119810_ok : checkTreeNode 11 72 11 [1,8,6,4,0,2,5,0,0,3] [] [] t119810 = true := by
  dsimp only [t119810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156909_ok,t156910_ok,t156911_ok,t156912_ok]
  decide +kernel
def t119809 : CertTree := (.branch false t156905 [(1,t156906),(4,t156907),(7,t156908)])
theorem t119809_ok : checkTreeNode 11 72 11 [1,0,5,4,0,2,6,0,7,3] [] [] t119809 = true := by
  dsimp only [t119809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156905_ok,t156906_ok,t156907_ok,t156908_ok]
  decide +kernel
def t119808 : CertTree := (.conflictDup 6 8 8 10)
theorem t119808_ok : checkTreeNode 11 72 11 [1,0,5,4,0,2,6,7,10,3] [] [] t119808 = true := by
  decide +kernel
def t119807 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t119807_ok : checkTreeNode 11 72 11 [1,0,5,4,10,2,6,7,0,3] [] [] t119807 = true := by
  decide +kernel
def t119806 : CertTree := (.conflictDup 1 3 5 8)
theorem t119806_ok : checkTreeNode 11 72 11 [1,10,5,4,0,2,6,7,0,3] [] [] t119806 = true := by
  decide +kernel
def t119805 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t119805_ok : checkTreeNode 11 72 11 [1,0,5,4,0,2,6,7,0,3] [10] [] t119805 = true := by
  decide +kernel
def t119804 : CertTree := (.advance 5 7 t156904)
theorem t119804_ok : checkTreeNode 11 72 11 [1,5,0,4,0,2,9,8,7,3] [] [] t119804 = true := by
  dsimp only [t119804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156904_ok]
  decide +kernel
def t119803 : CertTree := (.branch false t156901 [(4,t156902),(6,t156903)])
theorem t119803_ok : checkTreeNode 11 72 11 [1,5,8,4,0,2,0,9,7,3] [] [] t119803 = true := by
  dsimp only [t119803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156901_ok,t156902_ok,t156903_ok]
  decide +kernel
def t119802 : CertTree := (.advance 5 7 t156900)
theorem t119802_ok : checkTreeNode 11 72 11 [1,5,8,4,0,2,9,0,7,3] [] [] t119802 = true := by
  dsimp only [t119802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156900_ok]
  decide +kernel
def t119801 : CertTree := (.branch false t156897 [(2,t156898),(4,t156899)])
theorem t119801_ok : checkTreeNode 11 72 11 [1,5,0,4,0,2,8,7,9,3] [] [] t119801 = true := by
  dsimp only [t119801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156897_ok,t156898_ok,t156899_ok]
  decide +kernel
def t119800 : CertTree := (.advance 5 7 t156896)
theorem t119800_ok : checkTreeNode 11 72 11 [1,5,0,4,8,2,9,7,0,3] [] [] t119800 = true := by
  dsimp only [t119800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156896_ok]
  decide +kernel
def t119799 : CertTree := (.advance 8 10 t156895)
theorem t119799_ok : checkTreeNode 11 72 11 [1,5,0,4,0,2,7,10,8,3] [] [] t119799 = true := by
  dsimp only [t119799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156895_ok]
  decide +kernel
def t119798 : CertTree := (.advance 8 10 t156894)
theorem t119798_ok : checkTreeNode 11 72 11 [1,5,0,4,10,2,7,0,8,3] [] [] t119798 = true := by
  dsimp only [t119798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156894_ok]
  decide +kernel
def t119797 : CertTree := (.advance 8 10 t156893)
theorem t119797_ok : checkTreeNode 11 72 11 [1,5,10,4,0,2,7,0,8,3] [] [] t119797 = true := by
  dsimp only [t119797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156893_ok]
  decide +kernel
def t119796 : CertTree := (.dual 8 [(1,p 0x2a520e25061e394834418820c2)] [])
theorem t119796_ok : checkTreeNode 11 72 11 [1,5,0,4,0,2,7,0,8,3] [10] [] t119796 = true := by
  decide +kernel
def t119795 : CertTree := (.branch false t156890 [(2,t156891),(4,t156892)])
theorem t119795_ok : checkTreeNode 11 72 11 [1,5,0,4,0,2,7,8,10,3] [] [] t119795 = true := by
  dsimp only [t119795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156890_ok,t156891_ok,t156892_ok]
  decide +kernel
def t119794 : CertTree := (.branch false t156887 [(2,t156888),(8,t156889)])
theorem t119794_ok : checkTreeNode 11 72 11 [1,5,0,4,10,2,7,8,0,3] [] [] t119794 = true := by
  dsimp only [t119794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156887_ok,t156888_ok,t156889_ok]
  decide +kernel
def t119793 : CertTree := (.conflictDup 1 3 6 8)
theorem t119793_ok : checkTreeNode 11 72 11 [1,5,10,4,0,2,7,8,0,3] [] [] t119793 = true := by
  decide +kernel
def t119792 : CertTree := (.dual 10001 [(263,p 0x54a4a0524e292622394834518828c2),(1053,p 0x2a525029271e31482c418820c2),(789,p 0xa4a4294a)] [])
theorem t119792_ok : checkTreeNode 11 72 11 [1,5,0,4,0,2,7,8,0,3] [10] [] t119792 = true := by
  decide +kernel
def t119791 : CertTree := (.branch false t156883 [(2,t156884),(7,t156885),(8,t156886)])
theorem t119791_ok : checkTreeNode 11 72 11 [1,5,0,4,8,2,7,0,0,3] [] [] t119791 = true := by
  dsimp only [t119791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156883_ok,t156884_ok,t156885_ok,t156886_ok]
  decide +kernel
def t119790 : CertTree := (.conflictDup 1 3 8 10)
theorem t119790_ok : checkTreeNode 11 72 11 [1,5,8,4,0,2,7,0,10,3] [] [] t119790 = true := by
  decide +kernel
def t119789 : CertTree := (.conflictDup 1 4 6 8)
theorem t119789_ok : checkTreeNode 11 72 11 [1,5,8,4,0,2,7,10,0,3] [] [] t119789 = true := by
  decide +kernel
def t119788 : CertTree := (.conflictDup 2 4 4 6)
theorem t119788_ok : checkTreeNode 11 72 11 [1,5,8,4,10,2,7,0,0,3] [] [] t119788 = true := by
  decide +kernel
def t119787 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t119787_ok : checkTreeNode 11 72 11 [1,5,8,4,0,2,7,0,0,3] [10] [] t119787 = true := by
  decide +kernel
def t119786 : CertTree := (.conflictDup 3 6 8 10)
theorem t119786_ok : checkTreeNode 11 72 11 [1,5,0,4,7,2,0,8,10,3] [] [] t119786 = true := by
  decide +kernel
def t119785 : CertTree := (.dual 9998 [(769,p 0x15292814938a4984a4a3c618830c2),(3077,p 0x4a52)] [])
theorem t119785_ok : checkTreeNode 11 72 11 [1,5,0,4,7,2,10,8,0,3] [] [] t119785 = true := by
  decide +kernel
def t119784 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t119784_ok : checkTreeNode 11 72 11 [1,5,10,4,7,2,0,8,0,3] [] [] t119784 = true := by
  decide +kernel
def t119783 : CertTree := (.dual 9998 [(571,p 0x54a4a0a94730a39439c834618830c2),(858,p 0x2a52503c739839ca1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t119783_ok : checkTreeNode 11 72 11 [1,5,0,4,7,2,0,8,0,3] [10] [] t119783 = true := by
  decide +kernel
def t81342 : CertTree := (.branch false t119816 [(2,t119817),(4,t119818),(6,t119819)])
theorem t81342_ok : checkTreeNode 11 72 10 [1,7,0,4,0,2,0,5,6,3] [] [] t81342 = true := by
  dsimp only [t81342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119816_ok,t119817_ok,t119818_ok,t119819_ok]
  decide +kernel
def t81341 : CertTree := (.conflictDup 5 7 8 10)
theorem t81341_ok : checkTreeNode 11 72 10 [1,6,0,4,0,2,9,5,8,3] [] [] t81341 = true := by
  decide +kernel
def t81340 : CertTree := (.conflictDup 4 6 8 10)
theorem t81340_ok : checkTreeNode 11 72 10 [1,6,0,4,9,2,0,5,8,3] [] [] t81340 = true := by
  decide +kernel
def t81339 : CertTree := (.conflictDup 0 3 7 10)
theorem t81339_ok : checkTreeNode 11 72 10 [1,6,9,4,0,2,0,5,8,3] [] [] t81339 = true := by
  decide +kernel
def t81338 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t81338_ok : checkTreeNode 11 72 10 [1,6,0,4,0,2,0,5,8,3] [9] [] t81338 = true := by
  decide +kernel
def t81337 : CertTree := (.advance 5 7 t119815)
theorem t81337_ok : checkTreeNode 11 72 10 [1,6,0,4,0,2,8,5,9,3] [] [] t81337 = true := by
  dsimp only [t81337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119815_ok]
  decide +kernel
def t81336 : CertTree := (.conflictDup 3 5 6 8)
theorem t81336_ok : checkTreeNode 11 72 10 [1,6,0,4,9,2,8,5,0,3] [] [] t81336 = true := by
  decide +kernel
def t81335 : CertTree := (.conflictDup 2 4 6 8)
theorem t81335_ok : checkTreeNode 11 72 10 [1,6,9,4,0,2,8,5,0,3] [] [] t81335 = true := by
  decide +kernel
def t81334 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t81334_ok : checkTreeNode 11 72 10 [1,6,0,4,0,2,8,5,0,3] [9] [] t81334 = true := by
  decide +kernel
def t81333 : CertTree := (.conflictDup 3 5 8 10)
theorem t81333_ok : checkTreeNode 11 72 10 [1,6,0,4,8,2,0,5,9,3] [] [] t81333 = true := by
  decide +kernel
def t81332 : CertTree := (.conflictDup 3 6 6 8)
theorem t81332_ok : checkTreeNode 11 72 10 [1,6,0,4,8,2,9,5,0,3] [] [] t81332 = true := by
  decide +kernel
def t81331 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t81331_ok : checkTreeNode 11 72 10 [1,6,9,4,8,2,0,5,0,3] [] [] t81331 = true := by
  decide +kernel
def t81330 : CertTree := (.dual 12 [(1,p 0x54a4a0a92730939441c834618830c2)] [])
theorem t81330_ok : checkTreeNode 11 72 10 [1,6,0,4,8,2,0,5,0,3] [9] [] t81330 = true := by
  decide +kernel
def t81329 : CertTree := (.branch false t119811 [(1,t119812),(4,t119813),(7,t119814)])
theorem t81329_ok : checkTreeNode 11 72 10 [1,0,8,4,0,2,5,0,6,3] [] [] t81329 = true := by
  dsimp only [t81329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119811_ok,t119812_ok,t119813_ok,t119814_ok]
  decide +kernel
def t81328 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t81328_ok : checkTreeNode 11 72 10 [1,0,6,4,0,2,5,9,8,3] [] [] t81328 = true := by
  decide +kernel
def t81327 : CertTree := (.conflictDup 4 6 8 10)
theorem t81327_ok : checkTreeNode 11 72 10 [1,0,6,4,9,2,5,0,8,3] [] [] t81327 = true := by
  decide +kernel
def t81326 : CertTree := (.conflictDup 0 2 2 4)
theorem t81326_ok : checkTreeNode 11 72 10 [1,9,6,4,0,2,5,0,8,3] [] [] t81326 = true := by
  decide +kernel
def t81325 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t81325_ok : checkTreeNode 11 72 10 [1,0,6,4,0,2,5,0,8,3] [9] [] t81325 = true := by
  decide +kernel
def t81324 : CertTree := (.dual 10003 [(556,p 0x1e394818a3122082),(1111,p 0x1a314814a3122082)] [])
theorem t81324_ok : checkTreeNode 11 72 10 [1,0,6,4,0,2,5,8,9,3] [] [] t81324 = true := by
  decide +kernel
def t81323 : CertTree := (.conflictDup 3 5 6 8)
theorem t81323_ok : checkTreeNode 11 72 10 [1,0,6,4,9,2,5,8,0,3] [] [] t81323 = true := by
  decide +kernel
def t81322 : CertTree := (.conflictDup 1 3 5 8)
theorem t81322_ok : checkTreeNode 11 72 10 [1,9,6,4,0,2,5,8,0,3] [] [] t81322 = true := by
  decide +kernel
def t81321 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t81321_ok : checkTreeNode 11 72 10 [1,0,6,4,0,2,5,8,0,3] [9] [] t81321 = true := by
  decide +kernel
def t81320 : CertTree := (.advance 2 4 t119810)
theorem t81320_ok : checkTreeNode 11 72 10 [1,8,6,4,0,2,5,0,0,3] [] [] t81320 = true := by
  dsimp only [t81320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119810_ok]
  decide +kernel
def t81319 : CertTree := (.advance 8 10 t119809)
theorem t81319_ok : checkTreeNode 11 72 10 [1,0,5,4,0,2,6,0,7,3] [] [] t81319 = true := by
  dsimp only [t81319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119809_ok]
  decide +kernel
def t81318 : CertTree := (.branch false t119805 [(1,t119806),(4,t119807),(8,t119808)])
theorem t81318_ok : checkTreeNode 11 72 10 [1,0,5,4,0,2,6,7,0,3] [] [] t81318 = true := by
  dsimp only [t81318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119805_ok,t119806_ok,t119807_ok,t119808_ok]
  decide +kernel
def t81317 : CertTree := (.advance 8 10 t119804)
theorem t81317_ok : checkTreeNode 11 72 10 [1,5,0,4,0,2,9,8,7,3] [] [] t81317 = true := by
  dsimp only [t81317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119804_ok]
  decide +kernel
def t81316 : CertTree := (.conflictDup 3 6 7 9)
theorem t81316_ok : checkTreeNode 11 72 10 [1,5,0,4,9,2,0,8,7,3] [] [] t81316 = true := by
  decide +kernel
def t81315 : CertTree := (.conflictDup 1 4 7 10)
theorem t81315_ok : checkTreeNode 11 72 10 [1,5,9,4,0,2,0,8,7,3] [] [] t81315 = true := by
  decide +kernel
def t81314 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t81314_ok : checkTreeNode 11 72 10 [1,5,0,4,0,2,0,8,7,3] [9] [] t81314 = true := by
  decide +kernel
def t81313 : CertTree := (.advance 8 10 t119803)
theorem t81313_ok : checkTreeNode 11 72 10 [1,5,8,4,0,2,0,9,7,3] [] [] t81313 = true := by
  dsimp only [t81313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119803_ok]
  decide +kernel
def t81312 : CertTree := (.advance 8 10 t119802)
theorem t81312_ok : checkTreeNode 11 72 10 [1,5,8,4,0,2,9,0,7,3] [] [] t81312 = true := by
  dsimp only [t81312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119802_ok]
  decide +kernel
def t81311 : CertTree := (.conflictDup 1 3 3 5)
theorem t81311_ok : checkTreeNode 11 72 10 [1,5,8,4,9,2,0,0,7,3] [] [] t81311 = true := by
  decide +kernel
def t81310 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t81310_ok : checkTreeNode 11 72 10 [1,5,8,4,0,2,0,0,7,3] [9] [] t81310 = true := by
  decide +kernel
def t81309 : CertTree := (.conflictDup 5 7 8 10)
theorem t81309_ok : checkTreeNode 11 72 10 [1,5,0,4,0,2,9,7,8,3] [] [] t81309 = true := by
  decide +kernel
def t81308 : CertTree := (.conflictDup 4 6 8 10)
theorem t81308_ok : checkTreeNode 11 72 10 [1,5,0,4,9,2,0,7,8,3] [] [] t81308 = true := by
  decide +kernel
def t81307 : CertTree := (.conflictDup 1 4 7 10)
theorem t81307_ok : checkTreeNode 11 72 10 [1,5,9,4,0,2,0,7,8,3] [] [] t81307 = true := by
  decide +kernel
def t81306 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t81306_ok : checkTreeNode 11 72 10 [1,5,0,4,0,2,0,7,8,3] [9] [] t81306 = true := by
  decide +kernel
def t81305 : CertTree := (.advance 5 7 t119801)
theorem t81305_ok : checkTreeNode 11 72 10 [1,5,0,4,0,2,8,7,9,3] [] [] t81305 = true := by
  dsimp only [t81305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119801_ok]
  decide +kernel
def t81304 : CertTree := (.conflictDup 3 6 6 8)
theorem t81304_ok : checkTreeNode 11 72 10 [1,5,0,4,9,2,8,7,0,3] [] [] t81304 = true := by
  decide +kernel
def t81303 : CertTree := (.conflictDup 0 3 6 8)
theorem t81303_ok : checkTreeNode 11 72 10 [1,5,9,4,0,2,8,7,0,3] [] [] t81303 = true := by
  decide +kernel
def t81302 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t81302_ok : checkTreeNode 11 72 10 [1,5,0,4,0,2,8,7,0,3] [9] [] t81302 = true := by
  decide +kernel
def t81301 : CertTree := (.conflictDup 3 5 8 10)
theorem t81301_ok : checkTreeNode 11 72 10 [1,5,0,4,8,2,0,7,9,3] [] [] t81301 = true := by
  decide +kernel
def t81300 : CertTree := (.advance 4 6 t119800)
theorem t81300_ok : checkTreeNode 11 72 10 [1,5,0,4,8,2,9,7,0,3] [] [] t81300 = true := by
  dsimp only [t81300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119800_ok]
  decide +kernel
def t81299 : CertTree := (.conflictDup 1 3 3 6)
theorem t81299_ok : checkTreeNode 11 72 10 [1,5,9,4,8,2,0,7,0,3] [] [] t81299 = true := by
  decide +kernel
def t81298 : CertTree := (.dual 12 [(1,p 0x54a4a0a92730939441c834618830c2)] [])
theorem t81298_ok : checkTreeNode 11 72 10 [1,5,0,4,8,2,0,7,0,3] [9] [] t81298 = true := by
  decide +kernel
def t81297 : CertTree := (.branch false t119796 [(2,t119797),(4,t119798),(7,t119799)])
theorem t81297_ok : checkTreeNode 11 72 10 [1,5,0,4,0,2,7,0,8,3] [] [] t81297 = true := by
  dsimp only [t81297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119796_ok,t119797_ok,t119798_ok,t119799_ok]
  decide +kernel
def t81296 : CertTree := (.branch false t119792 [(2,t119793),(4,t119794),(8,t119795)])
theorem t81296_ok : checkTreeNode 11 72 10 [1,5,0,4,0,2,7,8,0,3] [] [] t81296 = true := by
  dsimp only [t81296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119792_ok,t119793_ok,t119794_ok,t119795_ok]
  decide +kernel
def t81295 : CertTree := (.advance 4 6 t119791)
theorem t81295_ok : checkTreeNode 11 72 10 [1,5,0,4,8,2,7,0,0,3] [] [] t81295 = true := by
  dsimp only [t81295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119791_ok]
  decide +kernel
def t81294 : CertTree := (.branch false t119787 [(4,t119788),(7,t119789),(8,t119790)])
theorem t81294_ok : checkTreeNode 11 72 10 [1,5,8,4,0,2,7,0,0,3] [] [] t81294 = true := by
  dsimp only [t81294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119787_ok,t119788_ok,t119789_ok,t119790_ok]
  decide +kernel
def t81293 : CertTree := (.branch false t119783 [(2,t119784),(6,t119785),(8,t119786)])
theorem t81293_ok : checkTreeNode 11 72 10 [1,5,0,4,7,2,0,8,0,3] [] [] t81293 = true := by
  dsimp only [t81293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119783_ok,t119784_ok,t119785_ok,t119786_ok]
  decide +kernel
def t81292 : CertTree := (.conflictDup 1 3 8 10)
theorem t81292_ok : checkTreeNode 11 72 10 [1,5,7,4,0,2,8,0,9,3] [] [] t81292 = true := by
  decide +kernel
def t81291 : CertTree := (.conflictDup 0 4 6 8)
theorem t81291_ok : checkTreeNode 11 72 10 [1,5,7,4,0,2,8,9,0,3] [] [] t81291 = true := by
  decide +kernel
def t81290 : CertTree := (.conflictDup 2 4 4 6)
theorem t81290_ok : checkTreeNode 11 72 10 [1,5,7,4,9,2,8,0,0,3] [] [] t81290 = true := by
  decide +kernel
def t81289 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t81289_ok : checkTreeNode 11 72 10 [1,5,7,4,0,2,8,0,0,3] [9] [] t81289 = true := by
  decide +kernel
def t47563 : CertTree := (.advance 8 10 t81342)
theorem t47563_ok : checkTreeNode 11 72 9 [1,7,0,4,0,2,0,5,6,3] [] [] t47563 = true := by
  dsimp only [t47563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81342_ok]
  decide +kernel
def t47562 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t47562_ok : checkTreeNode 11 72 9 [1,0,6,4,0,2,7,5,8,3] [] [] t47562 = true := by
  decide +kernel
def t47561 : CertTree := (.conflictDup 3 5 6 8)
theorem t47561_ok : checkTreeNode 11 72 9 [1,0,6,4,8,2,7,5,0,3] [] [] t47561 = true := by
  decide +kernel
def t47560 : CertTree := (.conflictDup 1 3 5 8)
theorem t47560_ok : checkTreeNode 11 72 9 [1,8,6,4,0,2,7,5,0,3] [] [] t47560 = true := by
  decide +kernel
def t47559 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394818a3162882),(2,p 0x2a525029271e314814a3122082),(2,p 0xa94940d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t47559_ok : checkTreeNode 11 72 9 [1,0,6,4,0,2,7,5,0,3] [8] [] t47559 = true := by
  decide +kernel
def t47558 : CertTree := (.branch false t81338 [(2,t81339),(4,t81340),(6,t81341)])
theorem t47558_ok : checkTreeNode 11 72 9 [1,6,0,4,0,2,0,5,8,3] [] [] t47558 = true := by
  dsimp only [t47558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81338_ok,t81339_ok,t81340_ok,t81341_ok]
  decide +kernel
def t47557 : CertTree := (.branch false t81334 [(2,t81335),(4,t81336),(8,t81337)])
theorem t47557_ok : checkTreeNode 11 72 9 [1,6,0,4,0,2,8,5,0,3] [] [] t47557 = true := by
  dsimp only [t47557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81334_ok,t81335_ok,t81336_ok,t81337_ok]
  decide +kernel
def t47556 : CertTree := (.branch false t81330 [(2,t81331),(6,t81332),(8,t81333)])
theorem t47556_ok : checkTreeNode 11 72 9 [1,6,0,4,8,2,0,5,0,3] [] [] t47556 = true := by
  dsimp only [t47556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81330_ok,t81331_ok,t81332_ok,t81333_ok]
  decide +kernel
def t47555 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t47555_ok : checkTreeNode 11 72 9 [1,6,8,4,0,2,0,5,0,3] [] [] t47555 = true := by
  decide +kernel
def t47554 : CertTree := (.dual 10 [(1,p 0xa94941320e61e314824418820c2),(1,p 0xa94941120e61a314824318818c2)] [])
theorem t47554_ok : checkTreeNode 11 72 9 [1,6,0,4,0,2,0,5,0,3] [8] [] t47554 = true := by
  decide +kernel
def t47553 : CertTree := (.dual 6 [(1,p 0x3c72904922082)] [])
theorem t47553_ok : checkTreeNode 11 72 9 [1,0,0,4,0,2,5,8,6,3] [] [] t47553 = true := by
  decide +kernel
def t47552 : CertTree := (.dual 9998 [(769,p 0x2a520e290612828941079a3082),(1154,p 0xa1082)] [])
theorem t47552_ok : checkTreeNode 11 72 9 [1,0,0,4,8,2,5,0,6,3] [] [] t47552 = true := by
  decide +kernel
def t47551 : CertTree := (.advance 8 10 t81329)
theorem t47551_ok : checkTreeNode 11 72 9 [1,0,8,4,0,2,5,0,6,3] [] [] t47551 = true := by
  dsimp only [t47551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81329_ok]
  decide +kernel
def t47550 : CertTree := (.conflictDup 0 2 8 10)
theorem t47550_ok : checkTreeNode 11 72 9 [1,8,0,4,0,2,5,0,6,3] [] [] t47550 = true := by
  decide +kernel
def t47549 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t47549_ok : checkTreeNode 11 72 9 [1,0,0,4,0,2,5,0,6,3] [8] [] t47549 = true := by
  decide +kernel
def t47548 : CertTree := (.branch false t81325 [(1,t81326),(4,t81327),(7,t81328)])
theorem t47548_ok : checkTreeNode 11 72 9 [1,0,6,4,0,2,5,0,8,3] [] [] t47548 = true := by
  dsimp only [t47548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81325_ok,t81326_ok,t81327_ok,t81328_ok]
  decide +kernel
def t47547 : CertTree := (.branch false t81321 [(1,t81322),(4,t81323),(8,t81324)])
theorem t47547_ok : checkTreeNode 11 72 9 [1,0,6,4,0,2,5,8,0,3] [] [] t47547 = true := by
  dsimp only [t47547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81321_ok,t81322_ok,t81323_ok,t81324_ok]
  decide +kernel
def t47546 : CertTree := (.conflictDup 2 4 4 6)
theorem t47546_ok : checkTreeNode 11 72 9 [1,0,6,4,8,2,5,0,0,3] [] [] t47546 = true := by
  decide +kernel
def t47545 : CertTree := (.advance 0 2 t81320)
theorem t47545_ok : checkTreeNode 11 72 9 [1,8,6,4,0,2,5,0,0,3] [] [] t47545 = true := by
  dsimp only [t47545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81320_ok]
  decide +kernel
def t47544 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t47544_ok : checkTreeNode 11 72 9 [1,0,6,4,0,2,5,0,0,3] [8] [] t47544 = true := by
  decide +kernel
def t47543 : CertTree := (.conflictDup 3 6 8 10)
theorem t47543_ok : checkTreeNode 11 72 9 [1,0,0,4,5,2,0,6,8,3] [] [] t47543 = true := by
  decide +kernel
def t47542 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t47542_ok : checkTreeNode 11 72 9 [1,0,0,4,5,2,8,6,0,3] [] [] t47542 = true := by
  decide +kernel
def t47541 : CertTree := (.dual 16 [(1,p 0x1529282241cc20e5122082),(2,p 0x1529282241cc1ce50e1882),(1,p 0x1529280a1082)] [])
theorem t47541_ok : checkTreeNode 11 72 9 [1,0,8,4,5,2,0,6,0,3] [] [] t47541 = true := by
  decide +kernel
def t47540 : CertTree := (.conflictDup 0 2 3 5)
theorem t47540_ok : checkTreeNode 11 72 9 [1,8,0,4,5,2,0,6,0,3] [] [] t47540 = true := by
  decide +kernel
def t47539 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t47539_ok : checkTreeNode 11 72 9 [1,0,0,4,5,2,0,6,0,3] [8] [] t47539 = true := by
  decide +kernel
def t47538 : CertTree := (.conflictDup 5 7 8 10)
theorem t47538_ok : checkTreeNode 11 72 9 [1,0,5,4,0,2,8,6,7,3] [] [] t47538 = true := by
  decide +kernel
def t47537 : CertTree := (.conflictDup 4 6 8 10)
theorem t47537_ok : checkTreeNode 11 72 9 [1,0,5,4,8,2,0,6,7,3] [] [] t47537 = true := by
  decide +kernel
def t47536 : CertTree := (.conflictDup 1 3 7 9)
theorem t47536_ok : checkTreeNode 11 72 9 [1,8,5,4,0,2,0,6,7,3] [] [] t47536 = true := by
  decide +kernel
def t47535 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t47535_ok : checkTreeNode 11 72 9 [1,0,5,4,0,2,0,6,7,3] [8] [] t47535 = true := by
  decide +kernel
def t47534 : CertTree := (.advance 2 4 t81319)
theorem t47534_ok : checkTreeNode 11 72 9 [1,0,5,4,0,2,6,0,7,3] [] [] t47534 = true := by
  dsimp only [t47534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81319_ok]
  decide +kernel
def t47533 : CertTree := (.advance 2 4 t81318)
theorem t47533_ok : checkTreeNode 11 72 9 [1,0,5,4,0,2,6,7,0,3] [] [] t47533 = true := by
  dsimp only [t47533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81318_ok]
  decide +kernel
def t47532 : CertTree := (.branch false t81314 [(2,t81315),(4,t81316),(6,t81317)])
theorem t47532_ok : checkTreeNode 11 72 9 [1,5,0,4,0,2,0,8,7,3] [] [] t47532 = true := by
  dsimp only [t47532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81314_ok,t81315_ok,t81316_ok,t81317_ok]
  decide +kernel
def t47531 : CertTree := (.conflictDup 5 7 8 10)
theorem t47531_ok : checkTreeNode 11 72 9 [1,5,0,4,0,2,8,0,7,3] [] [] t47531 = true := by
  decide +kernel
def t47530 : CertTree := (.conflictDup 4 6 8 10)
theorem t47530_ok : checkTreeNode 11 72 9 [1,5,0,4,8,2,0,0,7,3] [] [] t47530 = true := by
  decide +kernel
def t47529 : CertTree := (.branch false t81310 [(4,t81311),(6,t81312),(7,t81313)])
theorem t47529_ok : checkTreeNode 11 72 9 [1,5,8,4,0,2,0,0,7,3] [] [] t47529 = true := by
  dsimp only [t47529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81310_ok,t81311_ok,t81312_ok,t81313_ok]
  decide +kernel
def t47528 : CertTree := (.dual 10 [(1,p 0x55120e61e314824418820c2),(1,p 0x55120e61e314824318818c2)] [])
theorem t47528_ok : checkTreeNode 11 72 9 [1,5,0,4,0,2,0,0,7,3] [8] [] t47528 = true := by
  decide +kernel
def t47527 : CertTree := (.branch false t81306 [(2,t81307),(4,t81308),(6,t81309)])
theorem t47527_ok : checkTreeNode 11 72 9 [1,5,0,4,0,2,0,7,8,3] [] [] t47527 = true := by
  dsimp only [t47527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81306_ok,t81307_ok,t81308_ok,t81309_ok]
  decide +kernel
def t47526 : CertTree := (.branch false t81302 [(2,t81303),(4,t81304),(8,t81305)])
theorem t47526_ok : checkTreeNode 11 72 9 [1,5,0,4,0,2,8,7,0,3] [] [] t47526 = true := by
  dsimp only [t47526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81302_ok,t81303_ok,t81304_ok,t81305_ok]
  decide +kernel
def t47525 : CertTree := (.branch false t81298 [(2,t81299),(6,t81300),(8,t81301)])
theorem t47525_ok : checkTreeNode 11 72 9 [1,5,0,4,8,2,0,7,0,3] [] [] t47525 = true := by
  dsimp only [t47525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81298_ok,t81299_ok,t81300_ok,t81301_ok]
  decide +kernel
def t47524 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t47524_ok : checkTreeNode 11 72 9 [1,5,8,4,0,2,0,7,0,3] [] [] t47524 = true := by
  decide +kernel
def t47523 : CertTree := (.dual 10 [(1,p 0xa94941320e61e314824418820c2),(1,p 0xa94941120e61a314824318818c2)] [])
theorem t47523_ok : checkTreeNode 11 72 9 [1,5,0,4,0,2,0,7,0,3] [8] [] t47523 = true := by
  decide +kernel
def t47522 : CertTree := (.advance 5 7 t81297)
theorem t47522_ok : checkTreeNode 11 72 9 [1,5,0,4,0,2,7,0,8,3] [] [] t47522 = true := by
  dsimp only [t47522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81297_ok]
  decide +kernel
def t47521 : CertTree := (.advance 5 7 t81296)
theorem t47521_ok : checkTreeNode 11 72 9 [1,5,0,4,0,2,7,8,0,3] [] [] t47521 = true := by
  dsimp only [t47521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81296_ok]
  decide +kernel
def t47520 : CertTree := (.advance 5 7 t81295)
theorem t47520_ok : checkTreeNode 11 72 9 [1,5,0,4,8,2,7,0,0,3] [] [] t47520 = true := by
  dsimp only [t47520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81295_ok]
  decide +kernel
def t47519 : CertTree := (.advance 5 7 t81294)
theorem t47519_ok : checkTreeNode 11 72 9 [1,5,8,4,0,2,7,0,0,3] [] [] t47519 = true := by
  dsimp only [t47519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81294_ok]
  decide +kernel
def t47518 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t47518_ok : checkTreeNode 11 72 9 [1,5,0,4,0,2,7,0,0,3] [8] [] t47518 = true := by
  decide +kernel
def t47517 : CertTree := (.conflictDup 3 5 8 10)
theorem t47517_ok : checkTreeNode 11 72 9 [1,5,0,4,7,2,0,0,8,3] [] [] t47517 = true := by
  decide +kernel
def t47516 : CertTree := (.advance 4 6 t81293)
theorem t47516_ok : checkTreeNode 11 72 9 [1,5,0,4,7,2,0,8,0,3] [] [] t47516 = true := by
  dsimp only [t47516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81293_ok]
  decide +kernel
def t47515 : CertTree := (.dual 9998 [(526,p 0x555290714830a41442083c718838c2),(527,p 0x1544841c18c6),(1579,p 0x54842018c6),(526,p 0x264210)] [])
theorem t47515_ok : checkTreeNode 11 72 9 [1,5,0,4,7,2,8,0,0,3] [] [] t47515 = true := by
  decide +kernel
def t47514 : CertTree := (.conflictDup 1 3 3 6)
theorem t47514_ok : checkTreeNode 11 72 9 [1,5,8,4,7,2,0,0,0,3] [] [] t47514 = true := by
  decide +kernel
def t47513 : CertTree := (.dual 10001 [(513,p 0xaaaa94730939441c83c618830c2),(128,p 0xaaa990730839439c834618830c2),(1795,p 0x1544739c18c6),(1154,p 0x264210)] [])
theorem t47513_ok : checkTreeNode 11 72 9 [1,5,0,4,7,2,0,0,0,3] [8] [] t47513 = true := by
  decide +kernel
def t47512 : CertTree := (.conflictDup 2 4 8 10)
theorem t47512_ok : checkTreeNode 11 72 9 [1,5,7,4,0,2,0,0,8,3] [] [] t47512 = true := by
  decide +kernel
def t47511 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t47511_ok : checkTreeNode 11 72 9 [1,5,7,4,0,2,0,8,0,3] [] [] t47511 = true := by
  decide +kernel
def t47510 : CertTree := (.branch false t81289 [(4,t81290),(7,t81291),(8,t81292)])
theorem t47510_ok : checkTreeNode 11 72 9 [1,5,7,4,0,2,8,0,0,3] [] [] t47510 = true := by
  dsimp only [t47510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81289_ok,t81290_ok,t81291_ok,t81292_ok]
  decide +kernel
def t47509 : CertTree := (.conflictDup 1 3 3 5)
theorem t47509_ok : checkTreeNode 11 72 9 [1,5,7,4,8,2,0,0,0,3] [] [] t47509 = true := by
  decide +kernel
def t47508 : CertTree := (.dual 30 [(1,p 0xaaaa9473111ca40c51852882942),(2,p 0x2aaaa41cc3c62902946),(2,p 0x1554f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t47508_ok : checkTreeNode 11 72 9 [1,5,7,4,0,2,0,0,0,3] [8] [] t47508 = true := by
  decide +kernel
def t23892 : CertTree := (.conflictDup 5 7 8 10)
theorem t23892_ok : checkTreeNode 11 72 8 [1,0,0,4,0,2,7,5,6,3] [] [] t23892 = true := by
  decide +kernel
def t23891 : CertTree := (.conflictDup 4 6 8 10)
theorem t23891_ok : checkTreeNode 11 72 8 [1,0,0,4,7,2,0,5,6,3] [] [] t23891 = true := by
  decide +kernel
def t23890 : CertTree := (.conflictDup 2 4 7 9)
theorem t23890_ok : checkTreeNode 11 72 8 [1,0,7,4,0,2,0,5,6,3] [] [] t23890 = true := by
  decide +kernel
def t23889 : CertTree := (.advance 0 2 t47563)
theorem t23889_ok : checkTreeNode 11 72 8 [1,7,0,4,0,2,0,5,6,3] [] [] t23889 = true := by
  dsimp only [t23889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47563_ok]
  decide +kernel
def t23888 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t23888_ok : checkTreeNode 11 72 8 [1,0,0,4,0,2,0,5,6,3] [7] [] t23888 = true := by
  decide +kernel
def t23887 : CertTree := (.dual 20 [(1,p 0x4482905922082),(1,p 0x3c62905922082),(1,p 0x3c62904922082),(1,p 0xa1082)] [])
theorem t23887_ok : checkTreeNode 11 72 8 [1,0,0,4,0,2,6,5,7,3] [] [] t23887 = true := by
  decide +kernel
def t23886 : CertTree := (.conflictDup 3 5 6 8)
theorem t23886_ok : checkTreeNode 11 72 8 [1,0,0,4,7,2,6,5,0,3] [] [] t23886 = true := by
  decide +kernel
def t23885 : CertTree := (.conflictDup 2 4 6 8)
theorem t23885_ok : checkTreeNode 11 72 8 [1,0,7,4,0,2,6,5,0,3] [] [] t23885 = true := by
  decide +kernel
def t23884 : CertTree := (.conflictDup 0 2 5 7)
theorem t23884_ok : checkTreeNode 11 72 8 [1,7,0,4,0,2,6,5,0,3] [] [] t23884 = true := by
  decide +kernel
def t23883 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c4472906962882),(2,p 0x54a4a0524e3c62905922082),(2,p 0x2a525034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t23883_ok : checkTreeNode 11 72 8 [1,0,0,4,0,2,6,5,0,3] [7] [] t23883 = true := by
  decide +kernel
def t23882 : CertTree := (.conflictDup 3 5 8 10)
theorem t23882_ok : checkTreeNode 11 72 8 [1,0,0,4,6,2,0,5,7,3] [] [] t23882 = true := by
  decide +kernel
def t23881 : CertTree := (.conflictDup 3 6 6 8)
theorem t23881_ok : checkTreeNode 11 72 8 [1,0,0,4,6,2,7,5,0,3] [] [] t23881 = true := by
  decide +kernel
def t23880 : CertTree := (.dual 9998 [(333,p 0x54a4a0a94730939441c820e31a3082),(1667,p 0xa9494111ce60e1882)] [])
theorem t23880_ok : checkTreeNode 11 72 8 [1,0,7,4,6,2,0,5,0,3] [] [] t23880 = true := by
  decide +kernel
def t23879 : CertTree := (.conflictDup 0 2 4 6)
theorem t23879_ok : checkTreeNode 11 72 8 [1,7,0,4,6,2,0,5,0,3] [] [] t23879 = true := by
  decide +kernel
def t23878 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t23878_ok : checkTreeNode 11 72 8 [1,0,0,4,6,2,0,5,0,3] [7] [] t23878 = true := by
  decide +kernel
def t23877 : CertTree := (.conflictDup 2 4 8 10)
theorem t23877_ok : checkTreeNode 11 72 8 [1,0,6,4,0,2,0,5,7,3] [] [] t23877 = true := by
  decide +kernel
def t23876 : CertTree := (.branch false t47559 [(1,t47560),(4,t47561),(8,t47562)])
theorem t23876_ok : checkTreeNode 11 72 8 [1,0,6,4,0,2,7,5,0,3] [] [] t23876 = true := by
  dsimp only [t23876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47559_ok,t47560_ok,t47561_ok,t47562_ok]
  decide +kernel
def t23875 : CertTree := (.dual 9998 [(333,p 0x54a4a0a94730939441c820e31a3082),(1667,p 0xa9494111ce60e1882)] [])
theorem t23875_ok : checkTreeNode 11 72 8 [1,0,6,4,7,2,0,5,0,3] [] [] t23875 = true := by
  decide +kernel
def t23874 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t23874_ok : checkTreeNode 11 72 8 [1,7,6,4,0,2,0,5,0,3] [] [] t23874 = true := by
  decide +kernel
def t23873 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t23873_ok : checkTreeNode 11 72 8 [1,0,6,4,0,2,0,5,0,3] [7] [] t23873 = true := by
  decide +kernel
def t23872 : CertTree := (.branch false t47554 [(2,t47555),(4,t47556),(6,t47557),(8,t47558)])
theorem t23872_ok : checkTreeNode 11 72 8 [1,6,0,4,0,2,0,5,0,3] [] [] t23872 = true := by
  dsimp only [t23872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47554_ok,t47555_ok,t47556_ok,t47557_ok,t47558_ok]
  decide +kernel
def t23871 : CertTree := (.branch false t47549 [(1,t47550),(2,t47551),(4,t47552),(7,t47553)])
theorem t23871_ok : checkTreeNode 11 72 8 [1,0,0,4,0,2,5,0,6,3] [] [] t23871 = true := by
  dsimp only [t23871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47549_ok,t47550_ok,t47551_ok,t47552_ok,t47553_ok]
  decide +kernel
def t23870 : CertTree := (.branch false t47544 [(1,t47545),(4,t47546),(7,t47547),(8,t47548)])
theorem t23870_ok : checkTreeNode 11 72 8 [1,0,6,4,0,2,5,0,0,3] [] [] t23870 = true := by
  dsimp only [t23870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47544_ok,t47545_ok,t47546_ok,t47547_ok,t47548_ok]
  decide +kernel
def t23869 : CertTree := (.branch false t47539 [(1,t47540),(2,t47541),(6,t47542),(8,t47543)])
theorem t23869_ok : checkTreeNode 11 72 8 [1,0,0,4,5,2,0,6,0,3] [] [] t23869 = true := by
  dsimp only [t23869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47539_ok,t47540_ok,t47541_ok,t47542_ok,t47543_ok]
  decide +kernel
def t23868 : CertTree := (.branch false t47535 [(1,t47536),(4,t47537),(6,t47538)])
theorem t23868_ok : checkTreeNode 11 72 8 [1,0,5,4,0,2,0,6,7,3] [] [] t23868 = true := by
  dsimp only [t23868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47535_ok,t47536_ok,t47537_ok,t47538_ok]
  decide +kernel
def t23867 : CertTree := (.conflictDup 2 4 5 7)
theorem t23867_ok : checkTreeNode 11 72 8 [1,0,5,4,0,2,7,6,0,3] [] [] t23867 = true := by
  decide +kernel
def t23866 : CertTree := (.conflictDup 2 4 4 6)
theorem t23866_ok : checkTreeNode 11 72 8 [1,0,5,4,7,2,0,6,0,3] [] [] t23866 = true := by
  decide +kernel
def t23865 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t23865_ok : checkTreeNode 11 72 8 [1,7,5,4,0,2,0,6,0,3] [] [] t23865 = true := by
  decide +kernel
def t23864 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t23864_ok : checkTreeNode 11 72 8 [1,0,5,4,0,2,0,6,0,3] [7] [] t23864 = true := by
  decide +kernel
def t23863 : CertTree := (.advance 5 7 t47534)
theorem t23863_ok : checkTreeNode 11 72 8 [1,0,5,4,0,2,6,0,7,3] [] [] t23863 = true := by
  dsimp only [t23863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47534_ok]
  decide +kernel
def t23862 : CertTree := (.advance 5 7 t47533)
theorem t23862_ok : checkTreeNode 11 72 8 [1,0,5,4,0,2,6,7,0,3] [] [] t23862 = true := by
  dsimp only [t23862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47533_ok]
  decide +kernel
def t23861 : CertTree := (.conflictDup 2 4 4 6)
theorem t23861_ok : checkTreeNode 11 72 8 [1,0,5,4,7,2,6,0,0,3] [] [] t23861 = true := by
  decide +kernel
def t23860 : CertTree := (.conflictDup 0 2 5 7)
theorem t23860_ok : checkTreeNode 11 72 8 [1,7,5,4,0,2,6,0,0,3] [] [] t23860 = true := by
  decide +kernel
def t23859 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t23859_ok : checkTreeNode 11 72 8 [1,0,5,4,0,2,6,0,0,3] [7] [] t23859 = true := by
  decide +kernel
def t23858 : CertTree := (.branch false t47528 [(2,t47529),(4,t47530),(6,t47531),(7,t47532)])
theorem t23858_ok : checkTreeNode 11 72 8 [1,5,0,4,0,2,0,0,7,3] [] [] t23858 = true := by
  dsimp only [t23858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47528_ok,t47529_ok,t47530_ok,t47531_ok,t47532_ok]
  decide +kernel
def t23857 : CertTree := (.branch false t47523 [(2,t47524),(4,t47525),(6,t47526),(8,t47527)])
theorem t23857_ok : checkTreeNode 11 72 8 [1,5,0,4,0,2,0,7,0,3] [] [] t23857 = true := by
  dsimp only [t23857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47523_ok,t47524_ok,t47525_ok,t47526_ok,t47527_ok]
  decide +kernel
def t23856 : CertTree := (.branch false t47518 [(2,t47519),(4,t47520),(7,t47521),(8,t47522)])
theorem t23856_ok : checkTreeNode 11 72 8 [1,5,0,4,0,2,7,0,0,3] [] [] t23856 = true := by
  dsimp only [t23856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47518_ok,t47519_ok,t47520_ok,t47521_ok,t47522_ok]
  decide +kernel
def t23855 : CertTree := (.branch false t47513 [(2,t47514),(6,t47515),(7,t47516),(8,t47517)])
theorem t23855_ok : checkTreeNode 11 72 8 [1,5,0,4,7,2,0,0,0,3] [] [] t23855 = true := by
  dsimp only [t23855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47513_ok,t47514_ok,t47515_ok,t47516_ok,t47517_ok]
  decide +kernel
def t23854 : CertTree := (.branch false t47508 [(4,t47509),(6,t47510),(7,t47511),(8,t47512)])
theorem t23854_ok : checkTreeNode 11 72 8 [1,5,7,4,0,2,0,0,0,3] [] [] t23854 = true := by
  dsimp only [t23854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47508_ok,t47509_ok,t47510_ok,t47511_ok,t47512_ok]
  decide +kernel
def t23853 : CertTree := (.dual 10001 [(238,p 0x1555528e622394834618830c2),(714,p 0x1555120e61e314824418820c2),(715,p 0x1555120e61a314824318818c2),(476,p 0x5513c7398294a)] [])
theorem t23853_ok : checkTreeNode 11 72 8 [1,5,0,4,0,2,0,0,0,3] [7] [] t23853 = true := by
  decide +kernel
def t9411 : CertTree := (.branch false t23888 [(1,t23889),(2,t23890),(4,t23891),(6,t23892)])
theorem t9411_ok : checkTreeNode 11 72 7 [1,0,0,4,0,2,0,5,6,3] [] [] t9411 = true := by
  dsimp only [t9411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23888_ok,t23889_ok,t23890_ok,t23891_ok,t23892_ok]
  decide +kernel
def t9410 : CertTree := (.branch false t23883 [(1,t23884),(2,t23885),(4,t23886),(8,t23887)])
theorem t9410_ok : checkTreeNode 11 72 7 [1,0,0,4,0,2,6,5,0,3] [] [] t9410 = true := by
  dsimp only [t9410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23883_ok,t23884_ok,t23885_ok,t23886_ok,t23887_ok]
  decide +kernel
def t9409 : CertTree := (.branch false t23878 [(1,t23879),(2,t23880),(6,t23881),(8,t23882)])
theorem t9409_ok : checkTreeNode 11 72 7 [1,0,0,4,6,2,0,5,0,3] [] [] t9409 = true := by
  dsimp only [t9409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23878_ok,t23879_ok,t23880_ok,t23881_ok,t23882_ok]
  decide +kernel
def t9408 : CertTree := (.branch false t23873 [(1,t23874),(4,t23875),(6,t23876),(8,t23877)])
theorem t9408_ok : checkTreeNode 11 72 7 [1,0,6,4,0,2,0,5,0,3] [] [] t9408 = true := by
  dsimp only [t9408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23873_ok,t23874_ok,t23875_ok,t23876_ok,t23877_ok]
  decide +kernel
def t9407 : CertTree := (.advance 0 2 t23872)
theorem t9407_ok : checkTreeNode 11 72 7 [1,6,0,4,0,2,0,5,0,3] [] [] t9407 = true := by
  dsimp only [t9407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23872_ok]
  decide +kernel
def t9406 : CertTree := (.dual 50 [(2,p 0x1529282a51cc4472906962882),(4,p 0x1529282a41cc3c62905922082),(1,p 0x2a525034629048a1082)] [])
theorem t9406_ok : checkTreeNode 11 72 7 [1,0,0,4,0,2,0,5,0,3] [6] [] t9406 = true := by
  decide +kernel
def t9405 : CertTree := (.advance 5 7 t23871)
theorem t9405_ok : checkTreeNode 11 72 7 [1,0,0,4,0,2,5,0,6,3] [] [] t9405 = true := by
  dsimp only [t9405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23871_ok]
  decide +kernel
def t9404 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c4472905922082),(1,p 0x38a1082)] [])
theorem t9404_ok : checkTreeNode 11 72 7 [1,0,0,4,0,2,5,6,0,3] [] [] t9404 = true := by
  decide +kernel
def t9403 : CertTree := (.dual 10001 [(304,p 0xaaa520e290614828841079e3882),(237,p 0x555290714830a4147922082),(168,p 0x555290714830841448e1882),(507,p 0x2a890838841838e1882),(1115,p 0xa4a438a1082)] [])
theorem t9403_ok : checkTreeNode 11 72 7 [1,0,0,4,6,2,5,0,0,3] [] [] t9403 = true := by
  decide +kernel
def t9402 : CertTree := (.advance 5 7 t23870)
theorem t9402_ok : checkTreeNode 11 72 7 [1,0,6,4,0,2,5,0,0,3] [] [] t9402 = true := by
  dsimp only [t9402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23870_ok]
  decide +kernel
def t9401 : CertTree := (.conflictDup 0 2 5 7)
theorem t9401_ok : checkTreeNode 11 72 7 [1,6,0,4,0,2,5,0,0,3] [] [] t9401 = true := by
  decide +kernel
def t9400 : CertTree := (.dual 10001 [(159,p 0x1554a41c520c3c729079e3882),(952,p 0x1554a41c520c3c72906922082),(1111,p 0x25290a1082)] [])
theorem t9400_ok : checkTreeNode 11 72 7 [1,0,0,4,0,2,5,0,0,3] [6] [] t9400 = true := by
  decide +kernel
def t9399 : CertTree := (.conflictDup 3 5 8 10)
theorem t9399_ok : checkTreeNode 11 72 7 [1,0,0,4,5,2,0,0,6,3] [] [] t9399 = true := by
  decide +kernel
def t9398 : CertTree := (.advance 4 6 t23869)
theorem t9398_ok : checkTreeNode 11 72 7 [1,0,0,4,5,2,0,6,0,3] [] [] t9398 = true := by
  dsimp only [t9398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23869_ok]
  decide +kernel
def t9397 : CertTree := (.dual 10001 [(304,p 0xaaa520e290614828841079e3882),(237,p 0x555290714830a4147922082),(168,p 0x555290714830841448e1882),(507,p 0x2a890838841838e1882),(1115,p 0xa4a438a1082)] [])
theorem t9397_ok : checkTreeNode 11 72 7 [1,0,0,4,5,2,6,0,0,3] [] [] t9397 = true := by
  decide +kernel
def t9396 : CertTree := (.dual 9998 [(652,p 0xaaaa94730a39441c81ce31a3082),(218,p 0x5511ce70a1082),(1304,p 0x1521080a1082),(217,p 0x29290a1082)] [])
theorem t9396_ok : checkTreeNode 11 72 7 [1,0,6,4,5,2,0,0,0,3] [] [] t9396 = true := by
  decide +kernel
def t9395 : CertTree := (.conflictDup 0 2 4 6)
theorem t9395_ok : checkTreeNode 11 72 7 [1,6,0,4,5,2,0,0,0,3] [] [] t9395 = true := by
  decide +kernel
def t9394 : CertTree := (.dual 30 [(1,p 0x1555528e61072873906962882),(2,p 0xaaaa9073073945922082),(2,p 0x5553c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t9394_ok : checkTreeNode 11 72 7 [1,0,0,4,5,2,0,0,0,3] [6] [] t9394 = true := by
  decide +kernel
def t9393 : CertTree := (.conflictDup 2 4 8 10)
theorem t9393_ok : checkTreeNode 11 72 7 [1,0,5,4,0,2,0,0,6,3] [] [] t9393 = true := by
  decide +kernel
def t9392 : CertTree := (.branch false t23864 [(1,t23865),(4,t23866),(6,t23867),(8,t23868)])
theorem t9392_ok : checkTreeNode 11 72 7 [1,0,5,4,0,2,0,6,0,3] [] [] t9392 = true := by
  dsimp only [t9392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23864_ok,t23865_ok,t23866_ok,t23867_ok,t23868_ok]
  decide +kernel
def t9391 : CertTree := (.branch false t23859 [(1,t23860),(4,t23861),(7,t23862),(8,t23863)])
theorem t9391_ok : checkTreeNode 11 72 7 [1,0,5,4,0,2,6,0,0,3] [] [] t9391 = true := by
  dsimp only [t9391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23859_ok,t23860_ok,t23861_ok,t23862_ok,t23863_ok]
  decide +kernel
def t9390 : CertTree := (.dual 9998 [(652,p 0xaaaa94730a39441c81ce31a3082),(218,p 0x5511ce70a1082),(1304,p 0x1521080a1082),(217,p 0x29290a1082)] [])
theorem t9390_ok : checkTreeNode 11 72 7 [1,0,5,4,6,2,0,0,0,3] [] [] t9390 = true := by
  decide +kernel
def t9389 : CertTree := (.dual 10000 [(833,p 0x1555120e61a3148),(834,p 0x154d120e61a3148),(833,p 0x154cf1ce61a2948),(833,p 0x5513c7398294a)] [])
theorem t9389_ok : checkTreeNode 11 72 7 [1,6,5,4,0,2,0,0,0,3] [] [] t9389 = true := by
  decide +kernel
def t9388 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a3162882),(2,p 0x1555520e61e314814a3122082),(2,p 0xaaa78e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t9388_ok : checkTreeNode 11 72 7 [1,0,5,4,0,2,0,0,0,3] [6] [] t9388 = true := by
  decide +kernel
def t9387 : CertTree := (.branch false t23853 [(2,t23854),(4,t23855),(6,t23856),(7,t23857),(8,t23858)])
theorem t9387_ok : checkTreeNode 11 72 7 [1,5,0,4,0,2,0,0,0,3] [] [] t9387 = true := by
  dsimp only [t9387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23853_ok,t23854_ok,t23855_ok,t23856_ok,t23857_ok,t23858_ok]
  decide +kernel
def t2869 : CertTree := (.branch false t9406 [(1,t9407),(2,t9408),(4,t9409),(6,t9410),(8,t9411)])
theorem t2869_ok : checkTreeNode 11 72 6 [1,0,0,4,0,2,0,5,0,3] [] [] t2869 = true := by
  dsimp only [t2869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9406_ok,t9407_ok,t9408_ok,t9409_ok,t9410_ok,t9411_ok]
  decide +kernel
def t2868 : CertTree := (.branch false t9400 [(1,t9401),(2,t9402),(4,t9403),(7,t9404),(8,t9405)])
theorem t2868_ok : checkTreeNode 11 72 6 [1,0,0,4,0,2,5,0,0,3] [] [] t2868 = true := by
  dsimp only [t2868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9400_ok,t9401_ok,t9402_ok,t9403_ok,t9404_ok,t9405_ok]
  decide +kernel
def t2867 : CertTree := (.branch false t9394 [(1,t9395),(2,t9396),(6,t9397),(7,t9398),(8,t9399)])
theorem t2867_ok : checkTreeNode 11 72 6 [1,0,0,4,5,2,0,0,0,3] [] [] t2867 = true := by
  dsimp only [t2867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9394_ok,t9395_ok,t9396_ok,t9397_ok,t9398_ok,t9399_ok]
  decide +kernel
def t2866 : CertTree := (.branch false t9388 [(1,t9389),(4,t9390),(6,t9391),(7,t9392),(8,t9393)])
theorem t2866_ok : checkTreeNode 11 72 6 [1,0,5,4,0,2,0,0,0,3] [] [] t2866 = true := by
  dsimp only [t2866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9388_ok,t9389_ok,t9390_ok,t9391_ok,t9392_ok,t9393_ok]
  decide +kernel
def t2865 : CertTree := (.advance 0 2 t9387)
theorem t2865_ok : checkTreeNode 11 72 6 [1,5,0,4,0,2,0,0,0,3] [] [] t2865 = true := by
  dsimp only [t2865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9387_ok]
  decide +kernel
end Pure11L72
