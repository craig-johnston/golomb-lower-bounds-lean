import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207659 : CertTree := (.conflictDup 3 6 6 9)
theorem t207659_ok : checkTreeNode 12 85 15 [6,1,0,9,11,8,4,14,10,3,2] [] [] t207659 = true := by
  decide +kernel
def t207658 : CertTree := (.conflictDup 1 3 8 11)
theorem t207658_ok : checkTreeNode 12 85 15 [6,1,14,9,11,8,4,0,10,3,2] [] [] t207658 = true := by
  decide +kernel
def t207657 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207657_ok : checkTreeNode 12 85 15 [6,1,0,9,11,8,4,0,10,3,2] [14] [] t207657 = true := by
  decide +kernel
def t207656 : CertTree := (.conflictDup 0 3 8 10)
theorem t207656_ok : checkTreeNode 12 85 15 [6,1,10,0,8,12,4,9,14,3,2] [] [] t207656 = true := by
  decide +kernel
def t207655 : CertTree := (.conflictDup 1 4 5 8)
theorem t207655_ok : checkTreeNode 12 85 15 [6,1,10,14,8,12,4,9,0,3,2] [] [] t207655 = true := by
  decide +kernel
def t207654 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207654_ok : checkTreeNode 12 85 15 [6,1,10,0,8,12,4,9,0,3,2] [14] [] t207654 = true := by
  decide +kernel
def t200845 : CertTree := (.conflictDup 3 6 7 11)
theorem t200845_ok : checkTreeNode 12 85 14 [6,1,0,11,9,8,4,10,13,3,2] [] [] t200845 = true := by
  decide +kernel
def t200844 : CertTree := (.conflictDup 1 3 6 8)
theorem t200844_ok : checkTreeNode 12 85 14 [6,1,13,11,9,8,4,10,0,3,2] [] [] t200844 = true := by
  decide +kernel
def t200843 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200843_ok : checkTreeNode 12 85 14 [6,1,0,11,9,8,4,10,0,3,2] [13] [] t200843 = true := by
  decide +kernel
def t200842 : CertTree := (.conflictDup 3 6 7 10)
theorem t200842_ok : checkTreeNode 12 85 14 [6,1,0,10,9,8,4,11,13,3,2] [] [] t200842 = true := by
  decide +kernel
def t200841 : CertTree := (.conflictDup 2 4 5 8)
theorem t200841_ok : checkTreeNode 12 85 14 [6,1,13,10,9,8,4,11,0,3,2] [] [] t200841 = true := by
  decide +kernel
def t200840 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200840_ok : checkTreeNode 12 85 14 [6,1,0,10,9,8,4,11,0,3,2] [13] [] t200840 = true := by
  decide +kernel
def t200839 : CertTree := (.branch false t207657 [(2,t207658),(7,t207659)])
theorem t200839_ok : checkTreeNode 12 85 14 [6,1,0,9,11,8,4,0,10,3,2] [] [] t200839 = true := by
  dsimp only [t200839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207657_ok,t207658_ok,t207659_ok]
  decide +kernel
def t200838 : CertTree := (.conflictDup 3 6 7 11)
theorem t200838_ok : checkTreeNode 12 85 14 [6,1,0,9,11,8,4,10,13,3,2] [] [] t200838 = true := by
  decide +kernel
def t200837 : CertTree := (.conflictDup 1 3 6 8)
theorem t200837_ok : checkTreeNode 12 85 14 [6,1,13,9,11,8,4,10,0,3,2] [] [] t200837 = true := by
  decide +kernel
def t200836 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200836_ok : checkTreeNode 12 85 14 [6,1,0,9,11,8,4,10,0,3,2] [13] [] t200836 = true := by
  decide +kernel
def t200835 : CertTree := (.conflictDup 3 6 7 10)
theorem t200835_ok : checkTreeNode 12 85 14 [6,1,0,9,10,8,4,13,11,3,2] [] [] t200835 = true := by
  decide +kernel
def t200834 : CertTree := (.conflictDup 1 3 8 10)
theorem t200834_ok : checkTreeNode 12 85 14 [6,1,13,9,10,8,4,0,11,3,2] [] [] t200834 = true := by
  decide +kernel
def t200833 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200833_ok : checkTreeNode 12 85 14 [6,1,0,9,10,8,4,0,11,3,2] [13] [] t200833 = true := by
  decide +kernel
def t200832 : CertTree := (.conflictDup 4 6 8 11)
theorem t200832_ok : checkTreeNode 12 85 14 [6,1,0,9,10,8,4,11,13,3,2] [] [] t200832 = true := by
  decide +kernel
def t200831 : CertTree := (.conflictDup 1 4 5 8)
theorem t200831_ok : checkTreeNode 12 85 14 [6,1,13,9,10,8,4,11,0,3,2] [] [] t200831 = true := by
  decide +kernel
def t200830 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t200830_ok : checkTreeNode 12 85 14 [6,1,0,9,10,8,4,11,0,3,2] [13] [] t200830 = true := by
  decide +kernel
def t200829 : CertTree := (.branch false t207654 [(3,t207655),(8,t207656)])
theorem t200829_ok : checkTreeNode 12 85 14 [6,1,10,0,8,12,4,9,0,3,2] [] [] t200829 = true := by
  dsimp only [t200829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207654_ok,t207655_ok,t207656_ok]
  decide +kernel
def t200828 : CertTree := (.conflictDup 0 3 8 10)
theorem t200828_ok : checkTreeNode 12 85 14 [6,1,9,12,8,0,4,11,13,3,2] [] [] t200828 = true := by
  decide +kernel
def t200827 : CertTree := (.conflictDup 0 4 5 8)
theorem t200827_ok : checkTreeNode 12 85 14 [6,1,9,12,8,13,4,11,0,3,2] [] [] t200827 = true := by
  decide +kernel
def t200826 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t200826_ok : checkTreeNode 12 85 14 [6,1,9,12,8,0,4,11,0,3,2] [13] [] t200826 = true := by
  decide +kernel
def t200825 : CertTree := (.conflictDup 4 7 7 10)
theorem t200825_ok : checkTreeNode 12 85 14 [6,1,0,8,10,11,4,13,9,3,2] [] [] t200825 = true := by
  decide +kernel
def t200824 : CertTree := (.conflictDup 1 3 8 11)
theorem t200824_ok : checkTreeNode 12 85 14 [6,1,13,8,10,11,4,0,9,3,2] [] [] t200824 = true := by
  decide +kernel
def t200823 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200823_ok : checkTreeNode 12 85 14 [6,1,0,8,10,11,4,0,9,3,2] [13] [] t200823 = true := by
  decide +kernel
def t184930 : CertTree := (.branch false t200843 [(2,t200844),(8,t200845)])
theorem t184930_ok : checkTreeNode 12 85 13 [6,1,0,11,9,8,4,10,0,3,2] [] [] t184930 = true := by
  dsimp only [t184930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200843_ok,t200844_ok,t200845_ok]
  decide +kernel
def t184929 : CertTree := (.branch false t200840 [(2,t200841),(8,t200842)])
theorem t184929_ok : checkTreeNode 12 85 13 [6,1,0,10,9,8,4,11,0,3,2] [] [] t184929 = true := by
  dsimp only [t184929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200840_ok,t200841_ok,t200842_ok]
  decide +kernel
def t184928 : CertTree := (.advance 8 10 t200839)
theorem t184928_ok : checkTreeNode 12 85 13 [6,1,0,9,11,8,4,0,10,3,2] [] [] t184928 = true := by
  dsimp only [t184928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200839_ok]
  decide +kernel
def t184927 : CertTree := (.branch false t200836 [(2,t200837),(8,t200838)])
theorem t184927_ok : checkTreeNode 12 85 13 [6,1,0,9,11,8,4,10,0,3,2] [] [] t184927 = true := by
  dsimp only [t184927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200836_ok,t200837_ok,t200838_ok]
  decide +kernel
def t184926 : CertTree := (.branch false t200833 [(2,t200834),(7,t200835)])
theorem t184926_ok : checkTreeNode 12 85 13 [6,1,0,9,10,8,4,0,11,3,2] [] [] t184926 = true := by
  dsimp only [t184926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200833_ok,t200834_ok,t200835_ok]
  decide +kernel
def t184925 : CertTree := (.branch false t200830 [(2,t200831),(8,t200832)])
theorem t184925_ok : checkTreeNode 12 85 13 [6,1,0,9,10,8,4,11,0,3,2] [] [] t184925 = true := by
  dsimp only [t184925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200830_ok,t200831_ok,t200832_ok]
  decide +kernel
def t184924 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t184924_ok : checkTreeNode 12 85 13 [6,1,0,11,8,10,4,9,12,3,2] [] [] t184924 = true := by
  decide +kernel
def t184923 : CertTree := (.conflictDup 1 3 6 8)
theorem t184923_ok : checkTreeNode 12 85 13 [6,1,12,11,8,10,4,9,0,3,2] [] [] t184923 = true := by
  decide +kernel
def t184922 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184922_ok : checkTreeNode 12 85 13 [6,1,0,11,8,10,4,9,0,3,2] [12] [] t184922 = true := by
  decide +kernel
def t184921 : CertTree := (.conflictDup 0 3 8 11)
theorem t184921_ok : checkTreeNode 12 85 13 [6,1,10,0,8,0,4,9,12,3,2] [] [] t184921 = true := by
  decide +kernel
def t184920 : CertTree := (.advance 6 8 t200829)
theorem t184920_ok : checkTreeNode 12 85 13 [6,1,10,0,8,12,4,9,0,3,2] [] [] t184920 = true := by
  dsimp only [t184920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200829_ok]
  decide +kernel
def t184919 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143188),(2,p 0x318c)] [])
theorem t184919_ok : checkTreeNode 12 85 13 [6,1,10,12,8,0,4,9,0,3,2] [] [] t184919 = true := by
  decide +kernel
def t184918 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t184918_ok : checkTreeNode 12 85 13 [6,1,10,0,8,0,4,9,0,3,2] [12] [] t184918 = true := by
  decide +kernel
def t184917 : CertTree := (.conflictDup 4 6 8 11)
theorem t184917_ok : checkTreeNode 12 85 13 [6,1,0,11,8,9,4,10,12,3,2] [] [] t184917 = true := by
  decide +kernel
def t184916 : CertTree := (.conflictDup 2 4 5 8)
theorem t184916_ok : checkTreeNode 12 85 13 [6,1,12,11,8,9,4,10,0,3,2] [] [] t184916 = true := by
  decide +kernel
def t184915 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184915_ok : checkTreeNode 12 85 13 [6,1,0,11,8,9,4,10,0,3,2] [12] [] t184915 = true := by
  decide +kernel
def t184914 : CertTree := (.conflictDup 4 6 8 11)
theorem t184914_ok : checkTreeNode 12 85 13 [6,1,0,10,8,9,4,11,12,3,2] [] [] t184914 = true := by
  decide +kernel
def t184913 : CertTree := (.conflictDup 1 3 5 7)
theorem t184913_ok : checkTreeNode 12 85 13 [6,1,12,10,8,9,4,11,0,3,2] [] [] t184913 = true := by
  decide +kernel
def t184912 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184912_ok : checkTreeNode 12 85 13 [6,1,0,10,8,9,4,11,0,3,2] [12] [] t184912 = true := by
  decide +kernel
def t184911 : CertTree := (.conflictDup 3 5 8 11)
theorem t184911_ok : checkTreeNode 12 85 13 [6,1,0,9,8,10,4,11,12,3,2] [] [] t184911 = true := by
  decide +kernel
def t184910 : CertTree := (.conflictDup 1 4 4 7)
theorem t184910_ok : checkTreeNode 12 85 13 [6,1,12,9,8,10,4,11,0,3,2] [] [] t184910 = true := by
  decide +kernel
def t184909 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184909_ok : checkTreeNode 12 85 13 [6,1,0,9,8,10,4,11,0,3,2] [12] [] t184909 = true := by
  decide +kernel
def t184908 : CertTree := (.conflictDup 6 8 8 10)
theorem t184908_ok : checkTreeNode 12 85 13 [6,1,9,0,8,0,4,11,12,3,2] [] [] t184908 = true := by
  decide +kernel
def t184907 : CertTree := (.conflictDup 0 3 5 7)
theorem t184907_ok : checkTreeNode 12 85 13 [6,1,9,0,8,12,4,11,0,3,2] [] [] t184907 = true := by
  decide +kernel
def t184906 : CertTree := (.branch false t200826 [(5,t200827),(8,t200828)])
theorem t184906_ok : checkTreeNode 12 85 13 [6,1,9,12,8,0,4,11,0,3,2] [] [] t184906 = true := by
  dsimp only [t184906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200826_ok,t200827_ok,t200828_ok]
  decide +kernel
def t184905 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t184905_ok : checkTreeNode 12 85 13 [6,1,9,0,8,0,4,11,0,3,2] [12] [] t184905 = true := by
  decide +kernel
def t184904 : CertTree := (.branch false t200823 [(2,t200824),(7,t200825)])
theorem t184904_ok : checkTreeNode 12 85 13 [6,1,0,8,10,11,4,0,9,3,2] [] [] t184904 = true := by
  dsimp only [t184904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200823_ok,t200824_ok,t200825_ok]
  decide +kernel
def t184903 : CertTree := (.conflictDup 4 6 7 9)
theorem t184903_ok : checkTreeNode 12 85 13 [6,1,0,8,11,10,4,9,12,3,2] [] [] t184903 = true := by
  decide +kernel
def t184902 : CertTree := (.conflictDup 1 3 6 8)
theorem t184902_ok : checkTreeNode 12 85 13 [6,1,12,8,11,10,4,9,0,3,2] [] [] t184902 = true := by
  decide +kernel
def t184901 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184901_ok : checkTreeNode 12 85 13 [6,1,0,8,11,10,4,9,0,3,2] [12] [] t184901 = true := by
  decide +kernel
def t184900 : CertTree := (.dual 9998 [(385,p 0x2c518820c2),(1153,p 0x24418820c2)] [])
theorem t184900_ok : checkTreeNode 12 85 13 [6,1,0,8,11,9,4,10,12,3,2] [] [] t184900 = true := by
  decide +kernel
def t184899 : CertTree := (.conflictDup 1 3 5 7)
theorem t184899_ok : checkTreeNode 12 85 13 [6,1,12,8,11,9,4,10,0,3,2] [] [] t184899 = true := by
  decide +kernel
def t184898 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184898_ok : checkTreeNode 12 85 13 [6,1,0,8,11,9,4,10,0,3,2] [12] [] t184898 = true := by
  decide +kernel
def t184897 : CertTree := (.conflictDup 6 8 8 11)
theorem t184897_ok : checkTreeNode 12 85 13 [6,1,0,8,10,9,4,12,11,3,2] [] [] t184897 = true := by
  decide +kernel
def t184896 : CertTree := (.conflictDup 1 3 5 7)
theorem t184896_ok : checkTreeNode 12 85 13 [6,1,12,8,10,9,4,0,11,3,2] [] [] t184896 = true := by
  decide +kernel
def t184895 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t184895_ok : checkTreeNode 12 85 13 [6,1,0,8,10,9,4,0,11,3,2] [12] [] t184895 = true := by
  decide +kernel
def t184894 : CertTree := (.conflictDup 6 8 8 10)
theorem t184894_ok : checkTreeNode 12 85 13 [6,1,0,8,10,9,4,11,12,3,2] [] [] t184894 = true := by
  decide +kernel
def t184893 : CertTree := (.conflictDup 1 3 5 7)
theorem t184893_ok : checkTreeNode 12 85 13 [6,1,12,8,10,9,4,11,0,3,2] [] [] t184893 = true := by
  decide +kernel
def t184892 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184892_ok : checkTreeNode 12 85 13 [6,1,0,8,10,9,4,11,0,3,2] [12] [] t184892 = true := by
  decide +kernel
def t184891 : CertTree := (.conflictDup 3 5 8 11)
theorem t184891_ok : checkTreeNode 12 85 13 [6,1,0,8,9,10,4,11,12,3,2] [] [] t184891 = true := by
  decide +kernel
def t184890 : CertTree := (.conflictDup 0 3 4 6)
theorem t184890_ok : checkTreeNode 12 85 13 [6,1,12,8,9,10,4,11,0,3,2] [] [] t184890 = true := by
  decide +kernel
def t184889 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t184889_ok : checkTreeNode 12 85 13 [6,1,0,8,9,10,4,11,0,3,2] [12] [] t184889 = true := by
  decide +kernel
def t155738 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t155738_ok : checkTreeNode 12 85 12 [6,1,0,0,10,8,4,9,11,3,2] [] [] t155738 = true := by
  decide +kernel
def t155737 : CertTree := (.conflictDup 3 5 5 8)
theorem t155737_ok : checkTreeNode 12 85 12 [6,1,0,11,10,8,4,9,0,3,2] [] [] t155737 = true := by
  decide +kernel
def t155736 : CertTree := (.conflictDup 1 3 5 7)
theorem t155736_ok : checkTreeNode 12 85 12 [6,1,11,0,10,8,4,9,0,3,2] [] [] t155736 = true := by
  decide +kernel
def t155735 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t155735_ok : checkTreeNode 12 85 12 [6,1,0,0,10,8,4,9,0,3,2] [11] [] t155735 = true := by
  decide +kernel
def t155734 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t155734_ok : checkTreeNode 12 85 12 [6,1,0,10,0,8,4,9,11,3,2] [] [] t155734 = true := by
  decide +kernel
def t155733 : CertTree := (.conflictDup 3 5 5 8)
theorem t155733_ok : checkTreeNode 12 85 12 [6,1,0,10,11,8,4,9,0,3,2] [] [] t155733 = true := by
  decide +kernel
def t155732 : CertTree := (.conflictDup 2 4 5 8)
theorem t155732_ok : checkTreeNode 12 85 12 [6,1,11,10,0,8,4,9,0,3,2] [] [] t155732 = true := by
  decide +kernel
def t155731 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155731_ok : checkTreeNode 12 85 12 [6,1,0,10,0,8,4,9,0,3,2] [11] [] t155731 = true := by
  decide +kernel
def t155730 : CertTree := (.conflictDup 6 8 8 10)
theorem t155730_ok : checkTreeNode 12 85 12 [6,1,0,0,9,8,4,10,11,3,2] [] [] t155730 = true := by
  decide +kernel
def t155729 : CertTree := (.advance 5 7 t184930)
theorem t155729_ok : checkTreeNode 12 85 12 [6,1,0,11,9,8,4,10,0,3,2] [] [] t155729 = true := by
  dsimp only [t155729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184930_ok]
  decide +kernel
def t155728 : CertTree := (.conflictDup 1 3 5 7)
theorem t155728_ok : checkTreeNode 12 85 12 [6,1,11,0,9,8,4,10,0,3,2] [] [] t155728 = true := by
  decide +kernel
def t155727 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t155727_ok : checkTreeNode 12 85 12 [6,1,0,0,9,8,4,10,0,3,2] [11] [] t155727 = true := by
  decide +kernel
def t155726 : CertTree := (.dual 2 [(1,p 0x1121070e18c4)] [])
theorem t155726_ok : checkTreeNode 12 85 12 [6,1,0,10,9,8,4,0,11,3,2] [] [] t155726 = true := by
  decide +kernel
def t155725 : CertTree := (.advance 5 7 t184929)
theorem t155725_ok : checkTreeNode 12 85 12 [6,1,0,10,9,8,4,11,0,3,2] [] [] t155725 = true := by
  dsimp only [t155725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184929_ok]
  decide +kernel
def t155724 : CertTree := (.conflictDup 1 3 5 7)
theorem t155724_ok : checkTreeNode 12 85 12 [6,1,11,10,9,8,4,0,0,3,2] [] [] t155724 = true := by
  decide +kernel
def t155723 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t155723_ok : checkTreeNode 12 85 12 [6,1,0,10,9,8,4,0,0,3,2] [11] [] t155723 = true := by
  decide +kernel
def t155722 : CertTree := (.conflictDup 6 8 8 11)
theorem t155722_ok : checkTreeNode 12 85 12 [6,1,0,9,0,8,4,11,10,3,2] [] [] t155722 = true := by
  decide +kernel
def t155721 : CertTree := (.advance 5 7 t184928)
theorem t155721_ok : checkTreeNode 12 85 12 [6,1,0,9,11,8,4,0,10,3,2] [] [] t155721 = true := by
  dsimp only [t155721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184928_ok]
  decide +kernel
def t155720 : CertTree := (.conflictDup 1 3 5 7)
theorem t155720_ok : checkTreeNode 12 85 12 [6,1,11,9,0,8,4,0,10,3,2] [] [] t155720 = true := by
  decide +kernel
def t155719 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t155719_ok : checkTreeNode 12 85 12 [6,1,0,9,0,8,4,0,10,3,2] [11] [] t155719 = true := by
  decide +kernel
def t155718 : CertTree := (.conflictDup 6 8 8 10)
theorem t155718_ok : checkTreeNode 12 85 12 [6,1,0,9,0,8,4,10,11,3,2] [] [] t155718 = true := by
  decide +kernel
def t155717 : CertTree := (.advance 5 7 t184927)
theorem t155717_ok : checkTreeNode 12 85 12 [6,1,0,9,11,8,4,10,0,3,2] [] [] t155717 = true := by
  dsimp only [t155717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184927_ok]
  decide +kernel
def t155716 : CertTree := (.conflictDup 1 3 5 7)
theorem t155716_ok : checkTreeNode 12 85 12 [6,1,11,9,0,8,4,10,0,3,2] [] [] t155716 = true := by
  decide +kernel
def t155715 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155715_ok : checkTreeNode 12 85 12 [6,1,0,9,0,8,4,10,0,3,2] [11] [] t155715 = true := by
  decide +kernel
def t155714 : CertTree := (.advance 5 7 t184926)
theorem t155714_ok : checkTreeNode 12 85 12 [6,1,0,9,10,8,4,0,11,3,2] [] [] t155714 = true := by
  dsimp only [t155714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184926_ok]
  decide +kernel
def t155713 : CertTree := (.advance 5 7 t184925)
theorem t155713_ok : checkTreeNode 12 85 12 [6,1,0,9,10,8,4,11,0,3,2] [] [] t155713 = true := by
  dsimp only [t155713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184925_ok]
  decide +kernel
def t155712 : CertTree := (.conflictDup 1 3 5 7)
theorem t155712_ok : checkTreeNode 12 85 12 [6,1,11,9,10,8,4,0,0,3,2] [] [] t155712 = true := by
  decide +kernel
def t155711 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t155711_ok : checkTreeNode 12 85 12 [6,1,0,9,10,8,4,0,0,3,2] [11] [] t155711 = true := by
  decide +kernel
def t155710 : CertTree := (.dual 25 [(1,p 0x4c831439882c518828c2),(1,p 0x4c831439882c518820c2),(1,p 0x44731439882c518820c2)] [])
theorem t155710_ok : checkTreeNode 12 85 12 [6,1,0,10,8,0,4,11,9,3,2] [] [] t155710 = true := by
  decide +kernel
def t155709 : CertTree := (.dual 2 [(1,p 0x1121070e18c4)] [])
theorem t155709_ok : checkTreeNode 12 85 12 [6,1,0,10,8,11,4,0,9,3,2] [] [] t155709 = true := by
  decide +kernel
def t155708 : CertTree := (.conflictDup 1 3 8 10)
theorem t155708_ok : checkTreeNode 12 85 12 [6,1,11,10,8,0,4,0,9,3,2] [] [] t155708 = true := by
  decide +kernel
def t155707 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t155707_ok : checkTreeNode 12 85 12 [6,1,0,10,8,0,4,0,9,3,2] [11] [] t155707 = true := by
  decide +kernel
def t155706 : CertTree := (.conflictDup 5 7 8 10)
theorem t155706_ok : checkTreeNode 12 85 12 [6,1,0,0,8,10,4,9,11,3,2] [] [] t155706 = true := by
  decide +kernel
def t155705 : CertTree := (.branch false t184922 [(2,t184923),(8,t184924)])
theorem t155705_ok : checkTreeNode 12 85 12 [6,1,0,11,8,10,4,9,0,3,2] [] [] t155705 = true := by
  dsimp only [t155705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184922_ok,t184923_ok,t184924_ok]
  decide +kernel
def t155704 : CertTree := (.conflictDup 0 3 4 6)
theorem t155704_ok : checkTreeNode 12 85 12 [6,1,11,0,8,10,4,9,0,3,2] [] [] t155704 = true := by
  decide +kernel
def t155703 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t155703_ok : checkTreeNode 12 85 12 [6,1,0,0,8,10,4,9,0,3,2] [11] [] t155703 = true := by
  decide +kernel
def t155702 : CertTree := (.branch false t184918 [(3,t184919),(5,t184920),(8,t184921)])
theorem t155702_ok : checkTreeNode 12 85 12 [6,1,10,0,8,0,4,9,0,3,2] [] [] t155702 = true := by
  dsimp only [t155702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184918_ok,t184919_ok,t184920_ok,t184921_ok]
  decide +kernel
def t155701 : CertTree := (.conflictDup 6 8 8 10)
theorem t155701_ok : checkTreeNode 12 85 12 [6,1,0,0,8,9,4,10,11,3,2] [] [] t155701 = true := by
  decide +kernel
def t155700 : CertTree := (.branch false t184915 [(2,t184916),(8,t184917)])
theorem t155700_ok : checkTreeNode 12 85 12 [6,1,0,11,8,9,4,10,0,3,2] [] [] t155700 = true := by
  dsimp only [t155700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184915_ok,t184916_ok,t184917_ok]
  decide +kernel
def t155699 : CertTree := (.dual 2 [(2,p 0x94a42108)] [])
theorem t155699_ok : checkTreeNode 12 85 12 [6,1,11,0,8,9,4,10,0,3,2] [] [] t155699 = true := by
  decide +kernel
def t155698 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t155698_ok : checkTreeNode 12 85 12 [6,1,0,0,8,9,4,10,0,3,2] [11] [] t155698 = true := by
  decide +kernel
def t155697 : CertTree := (.dual 2 [(1,p 0x1121070e18c4)] [])
theorem t155697_ok : checkTreeNode 12 85 12 [6,1,0,10,8,9,4,0,11,3,2] [] [] t155697 = true := by
  decide +kernel
def t155696 : CertTree := (.branch false t184912 [(2,t184913),(8,t184914)])
theorem t155696_ok : checkTreeNode 12 85 12 [6,1,0,10,8,9,4,11,0,3,2] [] [] t155696 = true := by
  dsimp only [t155696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184912_ok,t184913_ok,t184914_ok]
  decide +kernel
def t155695 : CertTree := (.conflictDup 2 4 4 7)
theorem t155695_ok : checkTreeNode 12 85 12 [6,1,11,10,8,9,4,0,0,3,2] [] [] t155695 = true := by
  decide +kernel
def t155694 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t155694_ok : checkTreeNode 12 85 12 [6,1,0,10,8,9,4,0,0,3,2] [11] [] t155694 = true := by
  decide +kernel
def t155693 : CertTree := (.conflictDup 6 8 8 11)
theorem t155693_ok : checkTreeNode 12 85 12 [6,1,0,9,8,0,4,11,10,3,2] [] [] t155693 = true := by
  decide +kernel
def t155692 : CertTree := (.conflictDup 5 7 8 11)
theorem t155692_ok : checkTreeNode 12 85 12 [6,1,0,9,8,11,4,0,10,3,2] [] [] t155692 = true := by
  decide +kernel
def t155691 : CertTree := (.dual 9 [(1,p 0x2e4a0e4473143188),(1,p 0x1121071e318a)] [])
theorem t155691_ok : checkTreeNode 12 85 12 [6,1,11,9,8,0,4,0,10,3,2] [] [] t155691 = true := by
  decide +kernel
def t155690 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t155690_ok : checkTreeNode 12 85 12 [6,1,0,9,8,0,4,0,10,3,2] [11] [] t155690 = true := by
  decide +kernel
def t155689 : CertTree := (.conflictDup 5 7 8 10)
theorem t155689_ok : checkTreeNode 12 85 12 [6,1,0,9,8,10,4,0,11,3,2] [] [] t155689 = true := by
  decide +kernel
def t155688 : CertTree := (.branch false t184909 [(2,t184910),(8,t184911)])
theorem t155688_ok : checkTreeNode 12 85 12 [6,1,0,9,8,10,4,11,0,3,2] [] [] t155688 = true := by
  dsimp only [t155688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184909_ok,t184910_ok,t184911_ok]
  decide +kernel
def t155687 : CertTree := (.conflictDup 0 3 4 6)
theorem t155687_ok : checkTreeNode 12 85 12 [6,1,11,9,8,10,4,0,0,3,2] [] [] t155687 = true := by
  decide +kernel
def t155686 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t155686_ok : checkTreeNode 12 85 12 [6,1,0,9,8,10,4,0,0,3,2] [11] [] t155686 = true := by
  decide +kernel
def t155685 : CertTree := (.conflictDup 0 3 8 11)
theorem t155685_ok : checkTreeNode 12 85 12 [6,1,9,0,8,0,4,0,11,3,2] [] [] t155685 = true := by
  decide +kernel
def t155684 : CertTree := (.branch false t184905 [(3,t184906),(5,t184907),(8,t184908)])
theorem t155684_ok : checkTreeNode 12 85 12 [6,1,9,0,8,0,4,11,0,3,2] [] [] t155684 = true := by
  dsimp only [t155684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184905_ok,t184906_ok,t184907_ok,t184908_ok]
  decide +kernel
def t155683 : CertTree := (.dual 10000 [(1667,p 0xba2420e2c420c2104),(1666,p 0x1744841c2908)] [])
theorem t155683_ok : checkTreeNode 12 85 12 [6,1,9,0,8,11,4,0,0,3,2] [] [] t155683 = true := by
  decide +kernel
def t155682 : CertTree := (.dual 3 [(1,p 0x5d121071e318a)] [])
theorem t155682_ok : checkTreeNode 12 85 12 [6,1,9,11,8,0,4,0,0,3,2] [] [] t155682 = true := by
  decide +kernel
def t155681 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t155681_ok : checkTreeNode 12 85 12 [6,1,9,0,8,0,4,0,0,3,2] [11] [] t155681 = true := by
  decide +kernel
def t155680 : CertTree := (.dual 25 [(1,p 0x4c831439882c518828c2),(1,p 0x4c831439882c518820c2),(1,p 0x44731439882c518820c2)] [])
theorem t155680_ok : checkTreeNode 12 85 12 [6,1,0,8,10,0,4,11,9,3,2] [] [] t155680 = true := by
  decide +kernel
def t155679 : CertTree := (.advance 8 10 t184904)
theorem t155679_ok : checkTreeNode 12 85 12 [6,1,0,8,10,11,4,0,9,3,2] [] [] t155679 = true := by
  dsimp only [t155679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184904_ok]
  decide +kernel
def t155678 : CertTree := (.conflictDup 1 3 8 10)
theorem t155678_ok : checkTreeNode 12 85 12 [6,1,11,8,10,0,4,0,9,3,2] [] [] t155678 = true := by
  decide +kernel
def t155677 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t155677_ok : checkTreeNode 12 85 12 [6,1,0,8,10,0,4,0,9,3,2] [11] [] t155677 = true := by
  decide +kernel
def t155676 : CertTree := (.conflictDup 5 7 8 10)
theorem t155676_ok : checkTreeNode 12 85 12 [6,1,0,8,0,10,4,9,11,3,2] [] [] t155676 = true := by
  decide +kernel
def t155675 : CertTree := (.branch false t184901 [(2,t184902),(8,t184903)])
theorem t155675_ok : checkTreeNode 12 85 12 [6,1,0,8,11,10,4,9,0,3,2] [] [] t155675 = true := by
  dsimp only [t155675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184901_ok,t184902_ok,t184903_ok]
  decide +kernel
def t155674 : CertTree := (.dual 10000 [(3333,p 0xb4a4294a),(6667,p 0x294a)] [])
theorem t155674_ok : checkTreeNode 12 85 12 [6,1,11,8,0,10,4,9,0,3,2] [] [] t155674 = true := by
  decide +kernel
def t155673 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155673_ok : checkTreeNode 12 85 12 [6,1,0,8,0,10,4,9,0,3,2] [11] [] t155673 = true := by
  decide +kernel
def t155672 : CertTree := (.conflictDup 6 8 8 10)
theorem t155672_ok : checkTreeNode 12 85 12 [6,1,0,8,0,9,4,10,11,3,2] [] [] t155672 = true := by
  decide +kernel
def t155671 : CertTree := (.branch false t184898 [(2,t184899),(8,t184900)])
theorem t155671_ok : checkTreeNode 12 85 12 [6,1,0,8,11,9,4,10,0,3,2] [] [] t155671 = true := by
  dsimp only [t155671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184898_ok,t184899_ok,t184900_ok]
  decide +kernel
def t155670 : CertTree := (.dual 10000 [(3333,p 0xb4a4294a),(6667,p 0x294a)] [])
theorem t155670_ok : checkTreeNode 12 85 12 [6,1,11,8,0,9,4,10,0,3,2] [] [] t155670 = true := by
  decide +kernel
def t155669 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t155669_ok : checkTreeNode 12 85 12 [6,1,0,8,0,9,4,10,0,3,2] [11] [] t155669 = true := by
  decide +kernel
def t155668 : CertTree := (.branch false t184895 [(2,t184896),(7,t184897)])
theorem t155668_ok : checkTreeNode 12 85 12 [6,1,0,8,10,9,4,0,11,3,2] [] [] t155668 = true := by
  dsimp only [t155668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184895_ok,t184896_ok,t184897_ok]
  decide +kernel
def t155667 : CertTree := (.branch false t184892 [(2,t184893),(8,t184894)])
theorem t155667_ok : checkTreeNode 12 85 12 [6,1,0,8,10,9,4,11,0,3,2] [] [] t155667 = true := by
  dsimp only [t155667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184892_ok,t184893_ok,t184894_ok]
  decide +kernel
def t155666 : CertTree := (.conflictDup 2 4 4 6)
theorem t155666_ok : checkTreeNode 12 85 12 [6,1,11,8,10,9,4,0,0,3,2] [] [] t155666 = true := by
  decide +kernel
def t155665 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t155665_ok : checkTreeNode 12 85 12 [6,1,0,8,10,9,4,0,0,3,2] [11] [] t155665 = true := by
  decide +kernel
def t155664 : CertTree := (.conflictDup 6 8 8 11)
theorem t155664_ok : checkTreeNode 12 85 12 [6,1,0,8,9,0,4,11,10,3,2] [] [] t155664 = true := by
  decide +kernel
def t155663 : CertTree := (.conflictDup 5 7 8 11)
theorem t155663_ok : checkTreeNode 12 85 12 [6,1,0,8,9,11,4,0,10,3,2] [] [] t155663 = true := by
  decide +kernel
def t155662 : CertTree := (.dual 10000 [(3333,p 0x4c841c398c),(3334,p 0x318c)] [])
theorem t155662_ok : checkTreeNode 12 85 12 [6,1,11,8,9,0,4,0,10,3,2] [] [] t155662 = true := by
  decide +kernel
def t155661 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t155661_ok : checkTreeNode 12 85 12 [6,1,0,8,9,0,4,0,10,3,2] [11] [] t155661 = true := by
  decide +kernel
def t155660 : CertTree := (.conflictDup 5 7 8 10)
theorem t155660_ok : checkTreeNode 12 85 12 [6,1,0,8,9,10,4,0,11,3,2] [] [] t155660 = true := by
  decide +kernel
def t155659 : CertTree := (.branch false t184889 [(2,t184890),(8,t184891)])
theorem t155659_ok : checkTreeNode 12 85 12 [6,1,0,8,9,10,4,11,0,3,2] [] [] t155659 = true := by
  dsimp only [t155659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184889_ok,t184890_ok,t184891_ok]
  decide +kernel
def t155658 : CertTree := (.conflictDup 2 4 4 6)
theorem t155658_ok : checkTreeNode 12 85 12 [6,1,11,8,9,10,4,0,0,3,2] [] [] t155658 = true := by
  decide +kernel
def t155657 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t155657_ok : checkTreeNode 12 85 12 [6,1,0,8,9,10,4,0,0,3,2] [11] [] t155657 = true := by
  decide +kernel
def t115643 : CertTree := (.conflictDup 6 8 8 10)
theorem t115643_ok : checkTreeNode 12 85 11 [6,1,0,0,0,8,4,9,10,3,2] [] [] t115643 = true := by
  decide +kernel
def t115642 : CertTree := (.branch false t155735 [(2,t155736),(3,t155737),(8,t155738)])
theorem t115642_ok : checkTreeNode 12 85 11 [6,1,0,0,10,8,4,9,0,3,2] [] [] t115642 = true := by
  dsimp only [t115642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155735_ok,t155736_ok,t155737_ok,t155738_ok]
  decide +kernel
def t115641 : CertTree := (.branch false t155731 [(2,t155732),(4,t155733),(8,t155734)])
theorem t115641_ok : checkTreeNode 12 85 11 [6,1,0,10,0,8,4,9,0,3,2] [] [] t115641 = true := by
  dsimp only [t115641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155731_ok,t155732_ok,t155733_ok,t155734_ok]
  decide +kernel
def t115640 : CertTree := (.dual 10000 [(909,p 0x2e5a5025271e58841842082102),(909,p 0x1725281a2108),(4546,p 0x162108)] [])
theorem t115640_ok : checkTreeNode 12 85 11 [6,1,10,0,0,8,4,9,0,3,2] [] [] t115640 = true := by
  decide +kernel
def t115639 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t115639_ok : checkTreeNode 12 85 11 [6,1,0,0,0,8,4,9,0,3,2] [10] [] t115639 = true := by
  decide +kernel
def t115638 : CertTree := (.dual 2 [(1,p 0x842048e18c4),(1,p 0x84202108)] [])
theorem t115638_ok : checkTreeNode 12 85 11 [6,1,0,0,9,8,4,0,10,3,2] [] [] t115638 = true := by
  decide +kernel
def t115637 : CertTree := (.branch false t155727 [(2,t155728),(3,t155729),(8,t155730)])
theorem t115637_ok : checkTreeNode 12 85 11 [6,1,0,0,9,8,4,10,0,3,2] [] [] t115637 = true := by
  dsimp only [t115637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155727_ok,t155728_ok,t155729_ok,t155730_ok]
  decide +kernel
def t115636 : CertTree := (.branch false t155723 [(2,t155724),(7,t155725),(8,t155726)])
theorem t115636_ok : checkTreeNode 12 85 11 [6,1,0,10,9,8,4,0,0,3,2] [] [] t115636 = true := by
  dsimp only [t115636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155723_ok,t155724_ok,t155725_ok,t155726_ok]
  decide +kernel
def t115635 : CertTree := (.conflictDup 0 3 4 6)
theorem t115635_ok : checkTreeNode 12 85 11 [6,1,10,0,9,8,4,0,0,3,2] [] [] t115635 = true := by
  decide +kernel
def t115634 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t115634_ok : checkTreeNode 12 85 11 [6,1,0,0,9,8,4,0,0,3,2] [10] [] t115634 = true := by
  decide +kernel
def t115633 : CertTree := (.branch false t155719 [(2,t155720),(4,t155721),(7,t155722)])
theorem t115633_ok : checkTreeNode 12 85 11 [6,1,0,9,0,8,4,0,10,3,2] [] [] t115633 = true := by
  dsimp only [t115633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155719_ok,t155720_ok,t155721_ok,t155722_ok]
  decide +kernel
def t115632 : CertTree := (.branch false t155715 [(2,t155716),(4,t155717),(8,t155718)])
theorem t115632_ok : checkTreeNode 12 85 11 [6,1,0,9,0,8,4,10,0,3,2] [] [] t115632 = true := by
  dsimp only [t115632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155715_ok,t155716_ok,t155717_ok,t155718_ok]
  decide +kernel
def t115631 : CertTree := (.branch false t155711 [(2,t155712),(7,t155713),(8,t155714)])
theorem t115631_ok : checkTreeNode 12 85 11 [6,1,0,9,10,8,4,0,0,3,2] [] [] t115631 = true := by
  dsimp only [t115631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155711_ok,t155712_ok,t155713_ok,t155714_ok]
  decide +kernel
def t115630 : CertTree := (.dual 4 [(1,p 0x5d121071a2948),(1,p 0x4c8420294a),(1,p 0x4210)] [])
theorem t115630_ok : checkTreeNode 12 85 11 [6,1,10,9,0,8,4,0,0,3,2] [] [] t115630 = true := by
  decide +kernel
def t115629 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t115629_ok : checkTreeNode 12 85 11 [6,1,0,9,0,8,4,0,0,3,2] [10] [] t115629 = true := by
  decide +kernel
def t115628 : CertTree := (.conflictDup 6 8 8 11)
theorem t115628_ok : checkTreeNode 12 85 11 [6,1,0,0,8,0,4,10,9,3,2] [] [] t115628 = true := by
  decide +kernel
def t115627 : CertTree := (.conflictDup 5 7 8 11)
theorem t115627_ok : checkTreeNode 12 85 11 [6,1,0,0,8,10,4,0,9,3,2] [] [] t115627 = true := by
  decide +kernel
def t115626 : CertTree := (.branch false t155707 [(2,t155708),(5,t155709),(7,t155710)])
theorem t115626_ok : checkTreeNode 12 85 11 [6,1,0,10,8,0,4,0,9,3,2] [] [] t115626 = true := by
  dsimp only [t115626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155707_ok,t155708_ok,t155709_ok,t155710_ok]
  decide +kernel
def t115625 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t115625_ok : checkTreeNode 12 85 11 [6,1,10,0,8,0,4,0,9,3,2] [] [] t115625 = true := by
  decide +kernel
def t115624 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t115624_ok : checkTreeNode 12 85 11 [6,1,0,0,8,0,4,0,9,3,2] [10] [] t115624 = true := by
  decide +kernel
def t115623 : CertTree := (.conflictDup 6 8 8 10)
theorem t115623_ok : checkTreeNode 12 85 11 [6,1,0,0,8,0,4,9,10,3,2] [] [] t115623 = true := by
  decide +kernel
def t115622 : CertTree := (.branch false t155703 [(2,t155704),(3,t155705),(8,t155706)])
theorem t115622_ok : checkTreeNode 12 85 11 [6,1,0,0,8,10,4,9,0,3,2] [] [] t115622 = true := by
  dsimp only [t115622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155703_ok,t155704_ok,t155705_ok,t155706_ok]
  decide +kernel
def t115621 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t115621_ok : checkTreeNode 12 85 11 [6,1,0,10,8,0,4,9,0,3,2] [] [] t115621 = true := by
  decide +kernel
def t115620 : CertTree := (.advance 1 3 t155702)
theorem t115620_ok : checkTreeNode 12 85 11 [6,1,10,0,8,0,4,9,0,3,2] [] [] t115620 = true := by
  dsimp only [t115620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155702_ok]
  decide +kernel
def t115619 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t115619_ok : checkTreeNode 12 85 11 [6,1,0,0,8,0,4,9,0,3,2] [10] [] t115619 = true := by
  decide +kernel
def t115618 : CertTree := (.conflictDup 5 7 8 10)
theorem t115618_ok : checkTreeNode 12 85 11 [6,1,0,0,8,9,4,0,10,3,2] [] [] t115618 = true := by
  decide +kernel
def t115617 : CertTree := (.branch false t155698 [(2,t155699),(3,t155700),(8,t155701)])
theorem t115617_ok : checkTreeNode 12 85 11 [6,1,0,0,8,9,4,10,0,3,2] [] [] t115617 = true := by
  dsimp only [t115617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155698_ok,t155699_ok,t155700_ok,t155701_ok]
  decide +kernel
def t115616 : CertTree := (.branch false t155694 [(2,t155695),(7,t155696),(8,t155697)])
theorem t115616_ok : checkTreeNode 12 85 11 [6,1,0,10,8,9,4,0,0,3,2] [] [] t115616 = true := by
  dsimp only [t115616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155694_ok,t155695_ok,t155696_ok,t155697_ok]
  decide +kernel
def t115615 : CertTree := (.conflictDup 0 3 4 6)
theorem t115615_ok : checkTreeNode 12 85 11 [6,1,10,0,8,9,4,0,0,3,2] [] [] t115615 = true := by
  decide +kernel
def t115614 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t115614_ok : checkTreeNode 12 85 11 [6,1,0,0,8,9,4,0,0,3,2] [10] [] t115614 = true := by
  decide +kernel
def t115613 : CertTree := (.branch false t155690 [(2,t155691),(5,t155692),(7,t155693)])
theorem t115613_ok : checkTreeNode 12 85 11 [6,1,0,9,8,0,4,0,10,3,2] [] [] t115613 = true := by
  dsimp only [t115613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155690_ok,t155691_ok,t155692_ok,t155693_ok]
  decide +kernel
def t115612 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t115612_ok : checkTreeNode 12 85 11 [6,1,0,9,8,0,4,10,0,3,2] [] [] t115612 = true := by
  decide +kernel
def t115611 : CertTree := (.branch false t155686 [(2,t155687),(7,t155688),(8,t155689)])
theorem t115611_ok : checkTreeNode 12 85 11 [6,1,0,9,8,10,4,0,0,3,2] [] [] t115611 = true := by
  dsimp only [t115611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155686_ok,t155687_ok,t155688_ok,t155689_ok]
  decide +kernel
def t115610 : CertTree := (.conflictDup 0 3 3 5)
theorem t115610_ok : checkTreeNode 12 85 11 [6,1,10,9,8,0,4,0,0,3,2] [] [] t115610 = true := by
  decide +kernel
def t115609 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t115609_ok : checkTreeNode 12 85 11 [6,1,0,9,8,0,4,0,0,3,2] [10] [] t115609 = true := by
  decide +kernel
def t115608 : CertTree := (.branch false t155681 [(3,t155682),(5,t155683),(7,t155684),(8,t155685)])
theorem t115608_ok : checkTreeNode 12 85 11 [6,1,9,0,8,0,4,0,0,3,2] [] [] t115608 = true := by
  dsimp only [t115608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155681_ok,t155682_ok,t155683_ok,t155684_ok,t155685_ok]
  decide +kernel
def t115607 : CertTree := (.conflictDup 6 8 8 11)
theorem t115607_ok : checkTreeNode 12 85 11 [6,1,0,8,0,0,4,10,9,3,2] [] [] t115607 = true := by
  decide +kernel
def t115606 : CertTree := (.conflictDup 5 7 8 11)
theorem t115606_ok : checkTreeNode 12 85 11 [6,1,0,8,0,10,4,0,9,3,2] [] [] t115606 = true := by
  decide +kernel
def t115605 : CertTree := (.branch false t155677 [(2,t155678),(5,t155679),(7,t155680)])
theorem t115605_ok : checkTreeNode 12 85 11 [6,1,0,8,10,0,4,0,9,3,2] [] [] t115605 = true := by
  dsimp only [t115605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155677_ok,t155678_ok,t155679_ok,t155680_ok]
  decide +kernel
def t115604 : CertTree := (.dual 1 [(1,p 0x21081a294a)] [])
theorem t115604_ok : checkTreeNode 12 85 11 [6,1,10,8,0,0,4,0,9,3,2] [] [] t115604 = true := by
  decide +kernel
def t115603 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t115603_ok : checkTreeNode 12 85 11 [6,1,0,8,0,0,4,0,9,3,2] [10] [] t115603 = true := by
  decide +kernel
def t115602 : CertTree := (.conflictDup 6 8 8 10)
theorem t115602_ok : checkTreeNode 12 85 11 [6,1,0,8,0,0,4,9,10,3,2] [] [] t115602 = true := by
  decide +kernel
def t115601 : CertTree := (.branch false t155673 [(2,t155674),(4,t155675),(8,t155676)])
theorem t115601_ok : checkTreeNode 12 85 11 [6,1,0,8,0,10,4,9,0,3,2] [] [] t115601 = true := by
  dsimp only [t115601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155673_ok,t155674_ok,t155675_ok,t155676_ok]
  decide +kernel
def t115600 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t115600_ok : checkTreeNode 12 85 11 [6,1,0,8,10,0,4,9,0,3,2] [] [] t115600 = true := by
  decide +kernel
def t115599 : CertTree := (.dual 4 [(1,p 0x5c94a07962948),(2,p 0x1a294a)] [])
theorem t115599_ok : checkTreeNode 12 85 11 [6,1,10,8,0,0,4,9,0,3,2] [] [] t115599 = true := by
  decide +kernel
def t115598 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t115598_ok : checkTreeNode 12 85 11 [6,1,0,8,0,0,4,9,0,3,2] [10] [] t115598 = true := by
  decide +kernel
def t115597 : CertTree := (.conflictDup 5 7 8 10)
theorem t115597_ok : checkTreeNode 12 85 11 [6,1,0,8,0,9,4,0,10,3,2] [] [] t115597 = true := by
  decide +kernel
def t115596 : CertTree := (.branch false t155669 [(2,t155670),(4,t155671),(8,t155672)])
theorem t115596_ok : checkTreeNode 12 85 11 [6,1,0,8,0,9,4,10,0,3,2] [] [] t115596 = true := by
  dsimp only [t115596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155669_ok,t155670_ok,t155671_ok,t155672_ok]
  decide +kernel
def t115595 : CertTree := (.branch false t155665 [(2,t155666),(7,t155667),(8,t155668)])
theorem t115595_ok : checkTreeNode 12 85 11 [6,1,0,8,10,9,4,0,0,3,2] [] [] t115595 = true := by
  dsimp only [t115595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155665_ok,t155666_ok,t155667_ok,t155668_ok]
  decide +kernel
def t115594 : CertTree := (.dual 4 [(1,p 0x5d121071a2948),(1,p 0x4c8420294a),(1,p 0x4210)] [])
theorem t115594_ok : checkTreeNode 12 85 11 [6,1,10,8,0,9,4,0,0,3,2] [] [] t115594 = true := by
  decide +kernel
def t115593 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t115593_ok : checkTreeNode 12 85 11 [6,1,0,8,0,9,4,0,0,3,2] [10] [] t115593 = true := by
  decide +kernel
def t115592 : CertTree := (.branch false t155661 [(2,t155662),(5,t155663),(7,t155664)])
theorem t115592_ok : checkTreeNode 12 85 11 [6,1,0,8,9,0,4,0,10,3,2] [] [] t115592 = true := by
  dsimp only [t115592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155661_ok,t155662_ok,t155663_ok,t155664_ok]
  decide +kernel
def t115591 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t115591_ok : checkTreeNode 12 85 11 [6,1,0,8,9,0,4,10,0,3,2] [] [] t115591 = true := by
  decide +kernel
def t115590 : CertTree := (.branch false t155657 [(2,t155658),(7,t155659),(8,t155660)])
theorem t115590_ok : checkTreeNode 12 85 11 [6,1,0,8,9,10,4,0,0,3,2] [] [] t115590 = true := by
  dsimp only [t115590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155657_ok,t155658_ok,t155659_ok,t155660_ok]
  decide +kernel
def t115589 : CertTree := (.conflictDup 0 3 3 5)
theorem t115589_ok : checkTreeNode 12 85 11 [6,1,10,8,9,0,4,0,0,3,2] [] [] t115589 = true := by
  decide +kernel
def t115588 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t115588_ok : checkTreeNode 12 85 11 [6,1,0,8,9,0,4,0,0,3,2] [10] [] t115588 = true := by
  decide +kernel
def t76325 : CertTree := (.conflictDup 5 7 8 10)
theorem t76325_ok : checkTreeNode 12 85 10 [6,1,0,0,0,8,4,0,9,3,2] [] [] t76325 = true := by
  decide +kernel
def t76324 : CertTree := (.branch false t115639 [(2,t115640),(3,t115641),(4,t115642),(8,t115643)])
theorem t76324_ok : checkTreeNode 12 85 10 [6,1,0,0,0,8,4,9,0,3,2] [] [] t76324 = true := by
  dsimp only [t76324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115639_ok,t115640_ok,t115641_ok,t115642_ok,t115643_ok]
  decide +kernel
def t76323 : CertTree := (.branch false t115634 [(2,t115635),(3,t115636),(7,t115637),(8,t115638)])
theorem t76323_ok : checkTreeNode 12 85 10 [6,1,0,0,9,8,4,0,0,3,2] [] [] t76323 = true := by
  dsimp only [t76323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115634_ok,t115635_ok,t115636_ok,t115637_ok,t115638_ok]
  decide +kernel
def t76322 : CertTree := (.branch false t115629 [(2,t115630),(4,t115631),(7,t115632),(8,t115633)])
theorem t76322_ok : checkTreeNode 12 85 10 [6,1,0,9,0,8,4,0,0,3,2] [] [] t76322 = true := by
  dsimp only [t76322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115629_ok,t115630_ok,t115631_ok,t115632_ok,t115633_ok]
  decide +kernel
def t76321 : CertTree := (.dual 2 [(1,p 0x152108162108),(1,p 0x2108162108)] [])
theorem t76321_ok : checkTreeNode 12 85 10 [6,1,9,0,0,8,4,0,0,3,2] [] [] t76321 = true := by
  decide +kernel
def t76320 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t76320_ok : checkTreeNode 12 85 10 [6,1,0,0,0,8,4,0,0,3,2] [9] [] t76320 = true := by
  decide +kernel
def t76319 : CertTree := (.branch false t115624 [(2,t115625),(3,t115626),(5,t115627),(7,t115628)])
theorem t76319_ok : checkTreeNode 12 85 10 [6,1,0,0,8,0,4,0,9,3,2] [] [] t76319 = true := by
  dsimp only [t76319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115624_ok,t115625_ok,t115626_ok,t115627_ok,t115628_ok]
  decide +kernel
def t76318 : CertTree := (.branch false t115619 [(2,t115620),(3,t115621),(5,t115622),(8,t115623)])
theorem t76318_ok : checkTreeNode 12 85 10 [6,1,0,0,8,0,4,9,0,3,2] [] [] t76318 = true := by
  dsimp only [t76318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115619_ok,t115620_ok,t115621_ok,t115622_ok,t115623_ok]
  decide +kernel
def t76317 : CertTree := (.branch false t115614 [(2,t115615),(3,t115616),(7,t115617),(8,t115618)])
theorem t76317_ok : checkTreeNode 12 85 10 [6,1,0,0,8,9,4,0,0,3,2] [] [] t76317 = true := by
  dsimp only [t76317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115614_ok,t115615_ok,t115616_ok,t115617_ok,t115618_ok]
  decide +kernel
def t76316 : CertTree := (.branch false t115609 [(2,t115610),(5,t115611),(7,t115612),(8,t115613)])
theorem t76316_ok : checkTreeNode 12 85 10 [6,1,0,9,8,0,4,0,0,3,2] [] [] t76316 = true := by
  dsimp only [t76316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115609_ok,t115610_ok,t115611_ok,t115612_ok,t115613_ok]
  decide +kernel
def t76315 : CertTree := (.advance 1 3 t115608)
theorem t76315_ok : checkTreeNode 12 85 10 [6,1,9,0,8,0,4,0,0,3,2] [] [] t76315 = true := by
  dsimp only [t76315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115608_ok]
  decide +kernel
def t76314 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t76314_ok : checkTreeNode 12 85 10 [6,1,0,0,8,0,4,0,0,3,2] [9] [] t76314 = true := by
  decide +kernel
def t76313 : CertTree := (.branch false t115603 [(2,t115604),(4,t115605),(5,t115606),(7,t115607)])
theorem t76313_ok : checkTreeNode 12 85 10 [6,1,0,8,0,0,4,0,9,3,2] [] [] t76313 = true := by
  dsimp only [t76313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115603_ok,t115604_ok,t115605_ok,t115606_ok,t115607_ok]
  decide +kernel
def t76312 : CertTree := (.branch false t115598 [(2,t115599),(4,t115600),(5,t115601),(8,t115602)])
theorem t76312_ok : checkTreeNode 12 85 10 [6,1,0,8,0,0,4,9,0,3,2] [] [] t76312 = true := by
  dsimp only [t76312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115598_ok,t115599_ok,t115600_ok,t115601_ok,t115602_ok]
  decide +kernel
def t76311 : CertTree := (.branch false t115593 [(2,t115594),(4,t115595),(7,t115596),(8,t115597)])
theorem t76311_ok : checkTreeNode 12 85 10 [6,1,0,8,0,9,4,0,0,3,2] [] [] t76311 = true := by
  dsimp only [t76311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115593_ok,t115594_ok,t115595_ok,t115596_ok,t115597_ok]
  decide +kernel
def t76310 : CertTree := (.branch false t115588 [(2,t115589),(5,t115590),(7,t115591),(8,t115592)])
theorem t76310_ok : checkTreeNode 12 85 10 [6,1,0,8,9,0,4,0,0,3,2] [] [] t76310 = true := by
  dsimp only [t76310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115588_ok,t115589_ok,t115590_ok,t115591_ok,t115592_ok]
  decide +kernel
def t76309 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t76309_ok : checkTreeNode 12 85 10 [6,1,9,8,0,0,4,0,0,3,2] [] [] t76309 = true := by
  decide +kernel
def t76308 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t76308_ok : checkTreeNode 12 85 10 [6,1,0,8,0,0,4,0,0,3,2] [9] [] t76308 = true := by
  decide +kernel
def t41155 : CertTree := (.dual 2 [(1,p 0x44841c79648e18c4),(1,p 0x162108)] [])
theorem t41155_ok : checkTreeNode 12 85 9 [6,1,0,0,0,0,4,0,8,3,2] [] [] t41155 = true := by
  decide +kernel
def t41154 : CertTree := (.dual 9998 [(357,p 0x172d2816939344f2c518820c2),(357,p 0x172d2816939144f2c518820c2),(357,p 0x172d2816939144d2c518820c2),(715,p 0x79648e18c4)] [])
theorem t41154_ok : checkTreeNode 12 85 9 [6,1,0,0,0,0,4,8,0,3,2] [] [] t41154 = true := by
  decide +kernel
def t41153 : CertTree := (.branch false t76320 [(2,t76321),(3,t76322),(4,t76323),(7,t76324),(8,t76325)])
theorem t41153_ok : checkTreeNode 12 85 9 [6,1,0,0,0,8,4,0,0,3,2] [] [] t41153 = true := by
  dsimp only [t41153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76320_ok,t76321_ok,t76322_ok,t76323_ok,t76324_ok,t76325_ok]
  decide +kernel
def t41152 : CertTree := (.branch false t76314 [(2,t76315),(3,t76316),(5,t76317),(7,t76318),(8,t76319)])
theorem t41152_ok : checkTreeNode 12 85 9 [6,1,0,0,8,0,4,0,0,3,2] [] [] t41152 = true := by
  dsimp only [t41152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76314_ok,t76315_ok,t76316_ok,t76317_ok,t76318_ok,t76319_ok]
  decide +kernel
def t41151 : CertTree := (.branch false t76308 [(2,t76309),(4,t76310),(5,t76311),(7,t76312),(8,t76313)])
theorem t41151_ok : checkTreeNode 12 85 9 [6,1,0,8,0,0,4,0,0,3,2] [] [] t41151 = true := by
  dsimp only [t41151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76308_ok,t76309_ok,t76310_ok,t76311_ok,t76312_ok,t76313_ok]
  decide +kernel
def t41150 : CertTree := (.dual 5 [(1,p 0xba2420e3cb24420c2104),(1,p 0x1544841c7962108),(1,p 0x84206962108)] [])
theorem t41150_ok : checkTreeNode 12 85 9 [6,1,8,0,0,0,4,0,0,3,2] [] [] t41150 = true := by
  decide +kernel
def t41149 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t41149_ok : checkTreeNode 12 85 9 [6,1,0,0,0,0,4,0,0,3,2] [8] [] t41149 = true := by
  decide +kernel
def t20233 : CertTree := (.branch false t41149 [(2,t41150),(3,t41151),(4,t41152),(5,t41153),(7,t41154),(8,t41155)])
theorem t20233_ok : checkTreeNode 12 85 8 [6,1,0,0,0,0,4,0,0,3,2] [] [] t20233 = true := by
  dsimp only [t20233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41149_ok,t41150_ok,t41151_ok,t41152_ok,t41153_ok,t41154_ok,t41155_ok]
  decide +kernel
def t9199 : CertTree := (.dual 10000 [(833,p 0x2eb96839120c51e58a310b),(834,p 0x2e890838f1cc5163863107)] [])
theorem t9199_ok : checkTreeNode 12 85 7 [0,1,0,0,6,0,4,0,0,3,2] [] [] t9199 = true := by
  decide +kernel
def t9198 : CertTree := (.dual 8 [(1,p 0x2eb9483913c729058a3109),(1,p 0xc6305)] [])
theorem t9198_ok : checkTreeNode 12 85 7 [0,1,0,6,0,0,4,0,0,3,2] [] [] t9198 = true := by
  decide +kernel
def t9197 : CertTree := (.dual 10000 [(117,p 0x2eb96839344f1c830a410b),(430,p 0x2eb96839344f18830a410b),(117,p 0x2eb96839144f18830a410b),(78,p 0x2eb9683913cb1483084109),(860,p 0x1744841c79a4884187),(195,p 0x1344841c7964884187),(3203,p 0x3)] [])
theorem t9197_ok : checkTreeNode 12 85 7 [0,1,6,0,0,0,4,0,0,3,2] [] [] t9197 = true := by
  decide +kernel
def t9196 : CertTree := (.advance 0 2 t20233)
theorem t9196_ok : checkTreeNode 12 85 7 [6,1,0,0,0,0,4,0,0,3,2] [] [] t9196 = true := by
  dsimp only [t9196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20233_ok]
  decide +kernel
end Pure12L85
