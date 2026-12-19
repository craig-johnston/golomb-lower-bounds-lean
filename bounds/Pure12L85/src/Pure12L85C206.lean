import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t162896 : CertTree := (.conflictDup 6 8 8 11)
theorem t162896_ok : checkTreeNode 12 85 13 [1,9,7,0,4,0,2,12,6,5,3] [] [] t162896 = true := by
  decide +kernel
def t162895 : CertTree := (.conflictDup 5 7 8 11)
theorem t162895_ok : checkTreeNode 12 85 13 [1,9,7,0,4,12,2,0,6,5,3] [] [] t162895 = true := by
  decide +kernel
def t162894 : CertTree := (.conflictDup 1 3 3 5)
theorem t162894_ok : checkTreeNode 12 85 13 [1,9,7,12,4,0,2,0,6,5,3] [] [] t162894 = true := by
  decide +kernel
def t162893 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t162893_ok : checkTreeNode 12 85 13 [1,9,7,0,4,0,2,0,6,5,3] [12] [] t162893 = true := by
  decide +kernel
def t162892 : CertTree := (.conflictDup 0 3 8 10)
theorem t162892_ok : checkTreeNode 12 85 13 [1,10,6,0,4,0,2,7,12,5,3] [] [] t162892 = true := by
  decide +kernel
def t162891 : CertTree := (.conflictDup 1 3 4 6)
theorem t162891_ok : checkTreeNode 12 85 13 [1,10,6,0,4,12,2,7,0,5,3] [] [] t162891 = true := by
  decide +kernel
def t162890 : CertTree := (.conflictDup 1 3 3 5)
theorem t162890_ok : checkTreeNode 12 85 13 [1,10,6,12,4,0,2,7,0,5,3] [] [] t162890 = true := by
  decide +kernel
def t162889 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t162889_ok : checkTreeNode 12 85 13 [1,10,6,0,4,0,2,7,0,5,3] [12] [] t162889 = true := by
  decide +kernel
def t162888 : CertTree := (.conflictDup 0 3 8 10)
theorem t162888_ok : checkTreeNode 12 85 13 [1,6,10,0,4,0,2,9,12,5,3] [] [] t162888 = true := by
  decide +kernel
def t162887 : CertTree := (.conflictDup 1 3 4 6)
theorem t162887_ok : checkTreeNode 12 85 13 [1,6,10,0,4,12,2,9,0,5,3] [] [] t162887 = true := by
  decide +kernel
def t162886 : CertTree := (.conflictDup 1 3 3 5)
theorem t162886_ok : checkTreeNode 12 85 13 [1,6,10,12,4,0,2,9,0,5,3] [] [] t162886 = true := by
  decide +kernel
def t162885 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t162885_ok : checkTreeNode 12 85 13 [1,6,10,0,4,0,2,9,0,5,3] [12] [] t162885 = true := by
  decide +kernel
def t124977 : CertTree := (.branch false t162893 [(3,t162894),(5,t162895),(7,t162896)])
theorem t124977_ok : checkTreeNode 12 85 12 [1,9,7,0,4,0,2,0,6,5,3] [] [] t124977 = true := by
  dsimp only [t124977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162893_ok,t162894_ok,t162895_ok,t162896_ok]
  decide +kernel
def t124976 : CertTree := (.branch false t162889 [(3,t162890),(5,t162891),(8,t162892)])
theorem t124976_ok : checkTreeNode 12 85 12 [1,10,6,0,4,0,2,7,0,5,3] [] [] t124976 = true := by
  dsimp only [t124976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162889_ok,t162890_ok,t162891_ok,t162892_ok]
  decide +kernel
def t124975 : CertTree := (.branch false t162885 [(3,t162886),(5,t162887),(8,t162888)])
theorem t124975_ok : checkTreeNode 12 85 12 [1,6,10,0,4,0,2,9,0,5,3] [] [] t124975 = true := by
  dsimp only [t124975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162885_ok,t162886_ok,t162887_ok,t162888_ok]
  decide +kernel
def t124974 : CertTree := (.conflictDup 3 5 6 8)
theorem t124974_ok : checkTreeNode 12 85 12 [1,6,0,9,4,0,2,11,10,5,3] [] [] t124974 = true := by
  decide +kernel
def t124973 : CertTree := (.conflictDup 4 6 8 10)
theorem t124973_ok : checkTreeNode 12 85 12 [1,6,0,9,4,11,2,0,10,5,3] [] [] t124973 = true := by
  decide +kernel
def t124972 : CertTree := (.conflictDup 0 3 8 11)
theorem t124972_ok : checkTreeNode 12 85 12 [1,6,11,9,4,0,2,0,10,5,3] [] [] t124972 = true := by
  decide +kernel
def t124971 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t124971_ok : checkTreeNode 12 85 12 [1,6,0,9,4,0,2,0,10,5,3] [11] [] t124971 = true := by
  decide +kernel
def t124970 : CertTree := (.conflictDup 4 7 8 10)
theorem t124970_ok : checkTreeNode 12 85 12 [1,6,0,9,4,10,2,0,11,5,3] [] [] t124970 = true := by
  decide +kernel
def t124969 : CertTree := (.conflictDup 3 5 6 8)
theorem t124969_ok : checkTreeNode 12 85 12 [1,6,0,9,4,10,2,11,0,5,3] [] [] t124969 = true := by
  decide +kernel
def t124968 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t124968_ok : checkTreeNode 12 85 12 [1,6,11,9,4,10,2,0,0,5,3] [] [] t124968 = true := by
  decide +kernel
def t124967 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t124967_ok : checkTreeNode 12 85 12 [1,6,0,9,4,10,2,0,0,5,3] [11] [] t124967 = true := by
  decide +kernel
def t124966 : CertTree := (.conflictDup 2 4 8 11)
theorem t124966_ok : checkTreeNode 12 85 12 [1,6,10,9,4,0,2,0,11,5,3] [] [] t124966 = true := by
  decide +kernel
def t124965 : CertTree := (.conflictDup 3 5 6 8)
theorem t124965_ok : checkTreeNode 12 85 12 [1,6,10,9,4,0,2,11,0,5,3] [] [] t124965 = true := by
  decide +kernel
def t124964 : CertTree := (.conflictDup 3 5 5 7)
theorem t124964_ok : checkTreeNode 12 85 12 [1,6,10,9,4,11,2,0,0,5,3] [] [] t124964 = true := by
  decide +kernel
def t124963 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t124963_ok : checkTreeNode 12 85 12 [1,6,10,9,4,0,2,0,0,5,3] [11] [] t124963 = true := by
  decide +kernel
def t124962 : CertTree := (.conflictDup 0 3 8 10)
theorem t124962_ok : checkTreeNode 12 85 12 [1,6,9,0,4,0,2,10,11,5,3] [] [] t124962 = true := by
  decide +kernel
def t124961 : CertTree := (.conflictDup 1 3 4 6)
theorem t124961_ok : checkTreeNode 12 85 12 [1,6,9,0,4,11,2,10,0,5,3] [] [] t124961 = true := by
  decide +kernel
def t124960 : CertTree := (.conflictDup 1 3 3 5)
theorem t124960_ok : checkTreeNode 12 85 12 [1,6,9,11,4,0,2,10,0,5,3] [] [] t124960 = true := by
  decide +kernel
def t124959 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t124959_ok : checkTreeNode 12 85 12 [1,6,9,0,4,0,2,10,0,5,3] [11] [] t124959 = true := by
  decide +kernel
def t124958 : CertTree := (.conflictDup 2 4 8 11)
theorem t124958_ok : checkTreeNode 12 85 12 [1,6,9,10,4,0,2,0,11,5,3] [] [] t124958 = true := by
  decide +kernel
def t124957 : CertTree := (.dual 33 [(1,p 0xb96940b49c89062873103186),(2,p 0x5cb4a05a4e4483143988),(1,p 0x5ca4a04a4e4483143988)] [])
theorem t124957_ok : checkTreeNode 12 85 12 [1,6,9,10,4,0,2,11,0,5,3] [] [] t124957 = true := by
  decide +kernel
def t124956 : CertTree := (.conflictDup 1 3 4 6)
theorem t124956_ok : checkTreeNode 12 85 12 [1,6,9,10,4,11,2,0,0,5,3] [] [] t124956 = true := by
  decide +kernel
def t124955 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t124955_ok : checkTreeNode 12 85 12 [1,6,9,10,4,0,2,0,0,5,3] [11] [] t124955 = true := by
  decide +kernel
def t88064 : CertTree := (.advance 8 10 t124977)
theorem t88064_ok : checkTreeNode 12 85 11 [1,9,7,0,4,0,2,0,6,5,3] [] [] t88064 = true := by
  dsimp only [t88064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124977_ok]
  decide +kernel
def t88063 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t88063_ok : checkTreeNode 12 85 11 [1,0,6,0,4,0,2,7,10,5,3] [] [] t88063 = true := by
  decide +kernel
def t88062 : CertTree := (.dual 21 [(1,p 0x5cb4a05a4e2d2616929120831a3082),(1,p 0xb96940d14830e1882)] [])
theorem t88062_ok : checkTreeNode 12 85 11 [1,0,6,0,4,10,2,7,0,5,3] [] [] t88062 = true := by
  decide +kernel
def t88061 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398818c3162882)] [])
theorem t88061_ok : checkTreeNode 12 85 11 [1,0,6,10,4,0,2,7,0,5,3] [] [] t88061 = true := by
  decide +kernel
def t88060 : CertTree := (.advance 0 2 t124976)
theorem t88060_ok : checkTreeNode 12 85 11 [1,10,6,0,4,0,2,7,0,5,3] [] [] t88060 = true := by
  dsimp only [t88060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124976_ok]
  decide +kernel
def t88059 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t88059_ok : checkTreeNode 12 85 11 [1,0,6,0,4,0,2,7,0,5,3] [10] [] t88059 = true := by
  decide +kernel
def t88058 : CertTree := (.dual 10001 [(714,p 0x990628f2c518828c2),(715,p 0x88e628b2c318818c2)] [])
theorem t88058_ok : checkTreeNode 12 85 11 [1,6,0,0,4,0,2,10,9,5,3] [] [] t88058 = true := by
  decide +kernel
def t88057 : CertTree := (.conflictDup 4 6 8 10)
theorem t88057_ok : checkTreeNode 12 85 11 [1,6,0,0,4,10,2,0,9,5,3] [] [] t88057 = true := by
  decide +kernel
def t88056 : CertTree := (.conflictDup 3 5 8 10)
theorem t88056_ok : checkTreeNode 12 85 11 [1,6,0,10,4,0,2,0,9,5,3] [] [] t88056 = true := by
  decide +kernel
def t88055 : CertTree := (.conflictDup 0 3 8 11)
theorem t88055_ok : checkTreeNode 12 85 11 [1,6,10,0,4,0,2,0,9,5,3] [] [] t88055 = true := by
  decide +kernel
def t88054 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t88054_ok : checkTreeNode 12 85 11 [1,6,0,0,4,0,2,0,9,5,3] [10] [] t88054 = true := by
  decide +kernel
def t88053 : CertTree := (.dual 10001 [(714,p 0x990628f2c518828c2),(715,p 0x88e628b2c318818c2)] [])
theorem t88053_ok : checkTreeNode 12 85 11 [1,6,0,0,4,0,2,9,10,5,3] [] [] t88053 = true := by
  decide +kernel
def t88052 : CertTree := (.dual 1 [(1,p 0x25291218c6)] [])
theorem t88052_ok : checkTreeNode 12 85 11 [1,6,0,0,4,10,2,9,0,5,3] [] [] t88052 = true := by
  decide +kernel
def t88051 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t88051_ok : checkTreeNode 12 85 11 [1,6,0,10,4,0,2,9,0,5,3] [] [] t88051 = true := by
  decide +kernel
def t88050 : CertTree := (.advance 6 8 t124975)
theorem t88050_ok : checkTreeNode 12 85 11 [1,6,10,0,4,0,2,9,0,5,3] [] [] t88050 = true := by
  dsimp only [t88050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124975_ok]
  decide +kernel
def t88049 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t88049_ok : checkTreeNode 12 85 11 [1,6,0,0,4,0,2,9,0,5,3] [10] [] t88049 = true := by
  decide +kernel
def t88048 : CertTree := (.branch false t124971 [(2,t124972),(5,t124973),(7,t124974)])
theorem t88048_ok : checkTreeNode 12 85 11 [1,6,0,9,4,0,2,0,10,5,3] [] [] t88048 = true := by
  dsimp only [t88048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124971_ok,t124972_ok,t124973_ok,t124974_ok]
  decide +kernel
def t88047 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831441882c518828c2)] [])
theorem t88047_ok : checkTreeNode 12 85 11 [1,6,0,9,4,0,2,10,0,5,3] [] [] t88047 = true := by
  decide +kernel
def t88046 : CertTree := (.branch false t124967 [(2,t124968),(7,t124969),(8,t124970)])
theorem t88046_ok : checkTreeNode 12 85 11 [1,6,0,9,4,10,2,0,0,5,3] [] [] t88046 = true := by
  dsimp only [t88046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124967_ok,t124968_ok,t124969_ok,t124970_ok]
  decide +kernel
def t88045 : CertTree := (.branch false t124963 [(5,t124964),(7,t124965),(8,t124966)])
theorem t88045_ok : checkTreeNode 12 85 11 [1,6,10,9,4,0,2,0,0,5,3] [] [] t88045 = true := by
  dsimp only [t88045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124963_ok,t124964_ok,t124965_ok,t124966_ok]
  decide +kernel
def t88044 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t88044_ok : checkTreeNode 12 85 11 [1,6,0,9,4,0,2,0,0,5,3] [10] [] t88044 = true := by
  decide +kernel
def t88043 : CertTree := (.conflictDup 1 3 8 10)
theorem t88043_ok : checkTreeNode 12 85 11 [1,6,9,0,4,0,2,0,10,5,3] [] [] t88043 = true := by
  decide +kernel
def t88042 : CertTree := (.branch false t124959 [(3,t124960),(5,t124961),(8,t124962)])
theorem t88042_ok : checkTreeNode 12 85 11 [1,6,9,0,4,0,2,10,0,5,3] [] [] t88042 = true := by
  dsimp only [t88042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124959_ok,t124960_ok,t124961_ok,t124962_ok]
  decide +kernel
def t88041 : CertTree := (.conflictDup 0 3 4 7)
theorem t88041_ok : checkTreeNode 12 85 11 [1,6,9,0,4,10,2,0,0,5,3] [] [] t88041 = true := by
  decide +kernel
def t88040 : CertTree := (.branch false t124955 [(5,t124956),(7,t124957),(8,t124958)])
theorem t88040_ok : checkTreeNode 12 85 11 [1,6,9,10,4,0,2,0,0,5,3] [] [] t88040 = true := by
  dsimp only [t88040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124955_ok,t124956_ok,t124957_ok,t124958_ok]
  decide +kernel
def t88039 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t88039_ok : checkTreeNode 12 85 11 [1,6,9,0,4,0,2,0,0,5,3] [10] [] t88039 = true := by
  decide +kernel
def t52146 : CertTree := (.conflictDup 6 8 8 10)
theorem t52146_ok : checkTreeNode 12 85 10 [1,0,7,0,4,0,2,9,6,5,3] [] [] t52146 = true := by
  decide +kernel
def t52145 : CertTree := (.conflictDup 5 7 8 10)
theorem t52145_ok : checkTreeNode 12 85 10 [1,0,7,0,4,9,2,0,6,5,3] [] [] t52145 = true := by
  decide +kernel
def t52144 : CertTree := (.dual 10001 [(417,p 0x2e5a0e44831439881cc3162882),(833,p 0x2e520e3c7314398818c3162882)] [])
theorem t52144_ok : checkTreeNode 12 85 10 [1,0,7,9,4,0,2,0,6,5,3] [] [] t52144 = true := by
  decide +kernel
def t52143 : CertTree := (.advance 0 2 t88064)
theorem t52143_ok : checkTreeNode 12 85 10 [1,9,7,0,4,0,2,0,6,5,3] [] [] t52143 = true := by
  dsimp only [t52143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88064_ok]
  decide +kernel
def t52142 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t52142_ok : checkTreeNode 12 85 10 [1,0,7,0,4,0,2,0,6,5,3] [9] [] t52142 = true := by
  decide +kernel
def t52141 : CertTree := (.dual 48 [(2,p 0x99062873106962882),(1,p 0x88e62863105922082),(2,p 0x88e62863104922082),(3,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t52141_ok : checkTreeNode 12 85 10 [1,0,0,6,4,0,2,9,7,5,3] [] [] t52141 = true := by
  decide +kernel
def t52140 : CertTree := (.conflictDup 4 7 8 11)
theorem t52140_ok : checkTreeNode 12 85 10 [1,0,0,6,4,9,2,0,7,5,3] [] [] t52140 = true := by
  decide +kernel
def t52139 : CertTree := (.conflictDup 2 4 8 11)
theorem t52139_ok : checkTreeNode 12 85 10 [1,0,9,6,4,0,2,0,7,5,3] [] [] t52139 = true := by
  decide +kernel
def t52138 : CertTree := (.conflictDup 0 2 3 5)
theorem t52138_ok : checkTreeNode 12 85 10 [1,9,0,6,4,0,2,0,7,5,3] [] [] t52138 = true := by
  decide +kernel
def t52137 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t52137_ok : checkTreeNode 12 85 10 [1,0,0,6,4,0,2,0,7,5,3] [9] [] t52137 = true := by
  decide +kernel
def t52136 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t52136_ok : checkTreeNode 12 85 10 [1,0,6,0,4,0,2,9,7,5,3] [] [] t52136 = true := by
  decide +kernel
def t52135 : CertTree := (.conflictDup 4 7 8 11)
theorem t52135_ok : checkTreeNode 12 85 10 [1,0,6,0,4,9,2,0,7,5,3] [] [] t52135 = true := by
  decide +kernel
def t52134 : CertTree := (.conflictDup 2 4 8 11)
theorem t52134_ok : checkTreeNode 12 85 10 [1,0,6,9,4,0,2,0,7,5,3] [] [] t52134 = true := by
  decide +kernel
def t52133 : CertTree := (.conflictDup 1 3 8 11)
theorem t52133_ok : checkTreeNode 12 85 10 [1,9,6,0,4,0,2,0,7,5,3] [] [] t52133 = true := by
  decide +kernel
def t52132 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t52132_ok : checkTreeNode 12 85 10 [1,0,6,0,4,0,2,0,7,5,3] [9] [] t52132 = true := by
  decide +kernel
def t52131 : CertTree := (.branch false t88059 [(1,t88060),(3,t88061),(5,t88062),(8,t88063)])
theorem t52131_ok : checkTreeNode 12 85 10 [1,0,6,0,4,0,2,7,0,5,3] [] [] t52131 = true := by
  dsimp only [t52131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88059_ok,t88060_ok,t88061_ok,t88062_ok,t88063_ok]
  decide +kernel
def t52130 : CertTree := (.branch false t88054 [(2,t88055),(3,t88056),(5,t88057),(7,t88058)])
theorem t52130_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,2,0,9,5,3] [] [] t52130 = true := by
  dsimp only [t52130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88054_ok,t88055_ok,t88056_ok,t88057_ok,t88058_ok]
  decide +kernel
def t52129 : CertTree := (.branch false t88049 [(2,t88050),(3,t88051),(5,t88052),(8,t88053)])
theorem t52129_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,2,9,0,5,3] [] [] t52129 = true := by
  dsimp only [t52129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88049_ok,t88050_ok,t88051_ok,t88052_ok,t88053_ok]
  decide +kernel
def t52128 : CertTree := (.dual 4 [(1,p 0x2e890838b1c318818c2),(1,p 0x4d121071618c6)] [])
theorem t52128_ok : checkTreeNode 12 85 10 [1,6,0,0,4,9,2,0,0,5,3] [] [] t52128 = true := by
  decide +kernel
def t52127 : CertTree := (.branch false t88044 [(2,t88045),(5,t88046),(7,t88047),(8,t88048)])
theorem t52127_ok : checkTreeNode 12 85 10 [1,6,0,9,4,0,2,0,0,5,3] [] [] t52127 = true := by
  dsimp only [t52127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88044_ok,t88045_ok,t88046_ok,t88047_ok,t88048_ok]
  decide +kernel
def t52126 : CertTree := (.branch false t88039 [(3,t88040),(5,t88041),(7,t88042),(8,t88043)])
theorem t52126_ok : checkTreeNode 12 85 10 [1,6,9,0,4,0,2,0,0,5,3] [] [] t52126 = true := by
  dsimp only [t52126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88039_ok,t88040_ok,t88041_ok,t88042_ok,t88043_ok]
  decide +kernel
def t52125 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t52125_ok : checkTreeNode 12 85 10 [1,6,0,0,4,0,2,0,0,5,3] [9] [] t52125 = true := by
  decide +kernel
def t27454 : CertTree := (.branch false t52142 [(1,t52143),(3,t52144),(5,t52145),(7,t52146)])
theorem t27454_ok : checkTreeNode 12 85 9 [1,0,7,0,4,0,2,0,6,5,3] [] [] t27454 = true := by
  dsimp only [t27454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52142_ok,t52143_ok,t52144_ok,t52145_ok,t52146_ok]
  decide +kernel
def t27453 : CertTree := (.branch false t52137 [(1,t52138),(2,t52139),(5,t52140),(7,t52141)])
theorem t27453_ok : checkTreeNode 12 85 9 [1,0,0,6,4,0,2,0,7,5,3] [] [] t27453 = true := by
  dsimp only [t27453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52137_ok,t52138_ok,t52139_ok,t52140_ok,t52141_ok]
  decide +kernel
def t27452 : CertTree := (.branch false t52132 [(1,t52133),(3,t52134),(5,t52135),(7,t52136)])
theorem t27452_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,2,0,7,5,3] [] [] t27452 = true := by
  dsimp only [t27452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52132_ok,t52133_ok,t52134_ok,t52135_ok,t52136_ok]
  decide +kernel
def t27451 : CertTree := (.advance 6 8 t52131)
theorem t27451_ok : checkTreeNode 12 85 9 [1,0,6,0,4,0,2,7,0,5,3] [] [] t27451 = true := by
  dsimp only [t27451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52131_ok]
  decide +kernel
def t27450 : CertTree := (.branch false t52125 [(2,t52126),(3,t52127),(5,t52128),(7,t52129),(8,t52130)])
theorem t27450_ok : checkTreeNode 12 85 9 [1,6,0,0,4,0,2,0,0,5,3] [] [] t27450 = true := by
  dsimp only [t27450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52125_ok,t52126_ok,t52127_ok,t52128_ok,t52129_ok,t52130_ok]
  decide +kernel
def t13790 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t13790_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,2,7,6,5,3] [] [] t13790 = true := by
  decide +kernel
def t13789 : CertTree := (.conflictDup 4 6 8 10)
theorem t13789_ok : checkTreeNode 12 85 8 [1,0,0,0,4,7,2,0,6,5,3] [] [] t13789 = true := by
  decide +kernel
def t13788 : CertTree := (.conflictDup 3 5 8 10)
theorem t13788_ok : checkTreeNode 12 85 8 [1,0,0,7,4,0,2,0,6,5,3] [] [] t13788 = true := by
  decide +kernel
def t13787 : CertTree := (.advance 9 11 t27454)
theorem t13787_ok : checkTreeNode 12 85 8 [1,0,7,0,4,0,2,0,6,5,3] [] [] t13787 = true := by
  dsimp only [t13787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27454_ok]
  decide +kernel
def t13786 : CertTree := (.conflictDup 0 2 9 11)
theorem t13786_ok : checkTreeNode 12 85 8 [1,7,0,0,4,0,2,0,6,5,3] [] [] t13786 = true := by
  decide +kernel
def t13785 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t13785_ok : checkTreeNode 12 85 8 [1,0,0,0,4,0,2,0,6,5,3] [7] [] t13785 = true := by
  decide +kernel
def t13784 : CertTree := (.advance 9 11 t27453)
theorem t13784_ok : checkTreeNode 12 85 8 [1,0,0,6,4,0,2,0,7,5,3] [] [] t13784 = true := by
  dsimp only [t13784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27453_ok]
  decide +kernel
def t13783 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t13783_ok : checkTreeNode 12 85 8 [1,0,0,6,4,0,2,7,0,5,3] [] [] t13783 = true := by
  decide +kernel
def t13782 : CertTree := (.dual 10006 [(385,p 0xbae5a0e2d0616828a41079e3882),(1153,p 0x1744841c38e1882),(385,p 0x21080a1082)] [])
theorem t13782_ok : checkTreeNode 12 85 8 [1,0,0,6,4,7,2,0,0,5,3] [] [] t13782 = true := by
  decide +kernel
def t13781 : CertTree := (.dual 10000 [(106,p 0xbae5a0e5cb314418820c31e3882),(639,p 0x5d72d0722418a1cc4162882),(851,p 0x2e890838f18c50e1882),(106,p 0x25290a1082)] [])
theorem t13781_ok : checkTreeNode 12 85 8 [1,0,7,6,4,0,2,0,0,5,3] [] [] t13781 = true := by
  decide +kernel
def t13780 : CertTree := (.conflictDup 0 2 9 11)
theorem t13780_ok : checkTreeNode 12 85 8 [1,7,0,6,4,0,2,0,0,5,3] [] [] t13780 = true := by
  decide +kernel
def t13779 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t13779_ok : checkTreeNode 12 85 8 [1,0,0,6,4,0,2,0,0,5,3] [7] [] t13779 = true := by
  decide +kernel
def t13778 : CertTree := (.advance 9 11 t27452)
theorem t13778_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,2,0,7,5,3] [] [] t13778 = true := by
  dsimp only [t13778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27452_ok]
  decide +kernel
def t13777 : CertTree := (.advance 9 11 t27451)
theorem t13777_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,2,7,0,5,3] [] [] t13777 = true := by
  dsimp only [t13777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27451_ok]
  decide +kernel
def t13776 : CertTree := (.dual 10006 [(385,p 0xbae5a0e2d061682951c831e3882),(1153,p 0xba2420e14840e1882),(385,p 0x421010840a1082)] [])
theorem t13776_ok : checkTreeNode 12 85 8 [1,0,6,0,4,7,2,0,0,5,3] [] [] t13776 = true := by
  decide +kernel
def t13775 : CertTree := (.dual 10000 [(106,p 0xbae5a0e5cb314418820c31e3882),(639,p 0x5d72d0722418a1cc4162882),(851,p 0x2e890838f18c50e1882),(106,p 0x25290a1082)] [])
theorem t13775_ok : checkTreeNode 12 85 8 [1,0,6,7,4,0,2,0,0,5,3] [] [] t13775 = true := by
  decide +kernel
def t13774 : CertTree := (.conflictDup 0 2 9 11)
theorem t13774_ok : checkTreeNode 12 85 8 [1,7,6,0,4,0,2,0,0,5,3] [] [] t13774 = true := by
  decide +kernel
def t13773 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t13773_ok : checkTreeNode 12 85 8 [1,0,6,0,4,0,2,0,0,5,3] [7] [] t13773 = true := by
  decide +kernel
def t13772 : CertTree := (.advance 9 11 t27450)
theorem t13772_ok : checkTreeNode 12 85 8 [1,6,0,0,4,0,2,0,0,5,3] [] [] t13772 = true := by
  dsimp only [t13772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27450_ok]
  decide +kernel
def t6231 : CertTree := (.branch false t13785 [(1,t13786),(2,t13787),(3,t13788),(5,t13789),(7,t13790)])
theorem t6231_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,2,0,6,5,3] [] [] t6231 = true := by
  dsimp only [t6231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13785_ok,t13786_ok,t13787_ok,t13788_ok,t13789_ok,t13790_ok]
  decide +kernel
def t6230 : CertTree := (.conflictDup 6 8 9 11)
theorem t6230_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,2,6,0,5,3] [] [] t6230 = true := by
  decide +kernel
def t6229 : CertTree := (.conflictDup 5 7 9 11)
theorem t6229_ok : checkTreeNode 12 85 7 [1,0,0,0,4,6,2,0,0,5,3] [] [] t6229 = true := by
  decide +kernel
def t6228 : CertTree := (.branch false t13779 [(1,t13780),(2,t13781),(5,t13782),(7,t13783),(8,t13784)])
theorem t6228_ok : checkTreeNode 12 85 7 [1,0,0,6,4,0,2,0,0,5,3] [] [] t6228 = true := by
  dsimp only [t6228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13779_ok,t13780_ok,t13781_ok,t13782_ok,t13783_ok,t13784_ok]
  decide +kernel
def t6227 : CertTree := (.branch false t13773 [(1,t13774),(3,t13775),(5,t13776),(7,t13777),(8,t13778)])
theorem t6227_ok : checkTreeNode 12 85 7 [1,0,6,0,4,0,2,0,0,5,3] [] [] t6227 = true := by
  dsimp only [t6227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13773_ok,t13774_ok,t13775_ok,t13776_ok,t13777_ok,t13778_ok]
  decide +kernel
def t6226 : CertTree := (.advance 0 2 t13772)
theorem t6226_ok : checkTreeNode 12 85 7 [1,6,0,0,4,0,2,0,0,5,3] [] [] t6226 = true := by
  dsimp only [t6226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13772_ok]
  decide +kernel
def t6225 : CertTree := (.dual 48 [(2,p 0x2eb96839320c51e6962882),(1,p 0x2eb9283911cc51a5922082),(2,p 0x2eb9083911cc51a4922082),(3,p 0x2e890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t6225_ok : checkTreeNode 12 85 7 [1,0,0,0,4,0,2,0,0,5,3] [6] [] t6225 = true := by
  decide +kernel
def t2317 : CertTree := (.dual 48 [(2,p 0xb96a4972d072689e6962882),(1,p 0xb96a49725072279a5922082),(2,p 0xb96a49721072279a4922082),(3,p 0xb96a49121071e69638e1882),(1,p 0xb528421034b10840a1082)] [])
theorem t2317_ok : checkTreeNode 12 85 6 [1,0,0,0,0,0,2,0,4,0,3] [5] [] t2317 = true := by
  decide +kernel
def t2308 : CertTree := (.branch false t6225 [(1,t6226),(2,t6227),(3,t6228),(5,t6229),(7,t6230),(8,t6231)])
theorem t2308_ok : checkTreeNode 12 85 6 [1,0,0,0,4,0,2,0,0,5,3] [] [] t2308 = true := by
  dsimp only [t2308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6225_ok,t6226_ok,t6227_ok,t6228_ok,t6229_ok,t6230_ok,t6231_ok]
  decide +kernel
end Pure12L85
