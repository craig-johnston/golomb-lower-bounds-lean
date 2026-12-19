import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227479 : CertTree := (.conflictDup 3 6 7 10)
theorem t227479_ok : checkTreeNode 11 72 16 [2,1,8,13,4,10,6,15,7,5] [] [] t227479 = true := by
  decide +kernel
def t227478 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227478_ok : checkTreeNode 11 72 16 [2,1,8,13,4,10,6,0,7,5] [15] [] t227478 = true := by
  decide +kernel
def t227477 : CertTree := (.conflictDup 1 4 7 10)
theorem t227477_ok : checkTreeNode 11 72 16 [2,1,8,15,4,10,6,7,12,5] [] [] t227477 = true := by
  decide +kernel
def t227476 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t227476_ok : checkTreeNode 11 72 16 [2,1,8,0,4,10,6,7,12,5] [15] [] t227476 = true := by
  decide +kernel
def t223897 : CertTree := (.branch false t227478 [(7,t227479)])
theorem t223897_ok : checkTreeNode 11 72 15 [2,1,8,13,4,10,6,0,7,5] [] [] t223897 = true := by
  dsimp only [t223897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227478_ok,t227479_ok]
  decide +kernel
def t223896 : CertTree := (.branch false t227476 [(3,t227477)])
theorem t223896_ok : checkTreeNode 11 72 15 [2,1,8,0,4,10,6,7,12,5] [] [] t223896 = true := by
  dsimp only [t223896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227476_ok,t227477_ok]
  decide +kernel
def t223895 : CertTree := (.conflictDup 0 5 7 10)
theorem t223895_ok : checkTreeNode 11 72 15 [2,1,7,14,4,9,6,12,11,5] [] [] t223895 = true := by
  decide +kernel
def t223894 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t223894_ok : checkTreeNode 11 72 15 [2,1,7,0,4,9,6,12,11,5] [14] [] t223894 = true := by
  decide +kernel
def t223893 : CertTree := (.conflictDup 2 5 7 10)
theorem t223893_ok : checkTreeNode 11 72 15 [2,1,14,7,4,6,9,12,8,5] [] [] t223893 = true := by
  decide +kernel
def t223892 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223892_ok : checkTreeNode 11 72 15 [2,1,0,7,4,6,9,12,8,5] [14] [] t223892 = true := by
  decide +kernel
def t215383 : CertTree := (.conflictDup 4 6 7 9)
theorem t215383_ok : checkTreeNode 11 72 14 [2,1,8,0,4,13,6,10,7,5] [] [] t215383 = true := by
  decide +kernel
def t215382 : CertTree := (.conflictDup 1 4 7 10)
theorem t215382_ok : checkTreeNode 11 72 14 [2,1,8,13,4,0,6,10,7,5] [] [] t215382 = true := by
  decide +kernel
def t215381 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t215381_ok : checkTreeNode 11 72 14 [2,1,8,0,4,0,6,10,7,5] [13] [] t215381 = true := by
  decide +kernel
def t215380 : CertTree := (.conflictDup 4 7 7 9)
theorem t215380_ok : checkTreeNode 11 72 14 [2,1,8,0,4,10,6,13,7,5] [] [] t215380 = true := by
  decide +kernel
def t215379 : CertTree := (.advance 4 6 t223897)
theorem t215379_ok : checkTreeNode 11 72 14 [2,1,8,13,4,10,6,0,7,5] [] [] t215379 = true := by
  dsimp only [t215379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223897_ok]
  decide +kernel
def t215378 : CertTree := (.dual 6 [(1,p 0x54941c58a41842082102)] [])
theorem t215378_ok : checkTreeNode 11 72 14 [2,1,8,0,4,10,6,0,7,5] [13] [] t215378 = true := by
  decide +kernel
def t215377 : CertTree := (.advance 4 6 t223896)
theorem t215377_ok : checkTreeNode 11 72 14 [2,1,8,0,4,10,6,7,12,5] [] [] t215377 = true := by
  dsimp only [t215377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223896_ok]
  decide +kernel
def t215376 : CertTree := (.conflictDup 1 5 7 10)
theorem t215376_ok : checkTreeNode 11 72 14 [2,1,7,13,4,12,6,11,9,5] [] [] t215376 = true := by
  decide +kernel
def t215375 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t215375_ok : checkTreeNode 11 72 14 [2,1,7,0,4,12,6,11,9,5] [13] [] t215375 = true := by
  decide +kernel
def t215374 : CertTree := (.conflictDup 3 6 7 10)
theorem t215374_ok : checkTreeNode 11 72 14 [2,1,7,12,4,11,6,13,9,5] [] [] t215374 = true := by
  decide +kernel
def t215373 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t215373_ok : checkTreeNode 11 72 14 [2,1,7,12,4,11,6,0,9,5] [13] [] t215373 = true := by
  decide +kernel
def t215372 : CertTree := (.branch false t223894 [(3,t223895)])
theorem t215372_ok : checkTreeNode 11 72 14 [2,1,7,0,4,9,6,12,11,5] [] [] t215372 = true := by
  dsimp only [t215372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223894_ok,t223895_ok]
  decide +kernel
def t215371 : CertTree := (.branch false t223892 [(2,t223893)])
theorem t215371_ok : checkTreeNode 11 72 14 [2,1,0,7,4,6,9,12,8,5] [] [] t215371 = true := by
  dsimp only [t215371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223892_ok,t223893_ok]
  decide +kernel
def t197934 : CertTree := (.branch false t215381 [(3,t215382),(5,t215383)])
theorem t197934_ok : checkTreeNode 11 72 13 [2,1,8,0,4,0,6,10,7,5] [] [] t197934 = true := by
  dsimp only [t197934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215381_ok,t215382_ok,t215383_ok]
  decide +kernel
def t197933 : CertTree := (.branch false t215378 [(3,t215379),(7,t215380)])
theorem t197933_ok : checkTreeNode 11 72 13 [2,1,8,0,4,10,6,0,7,5] [] [] t197933 = true := by
  dsimp only [t197933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215378_ok,t215379_ok,t215380_ok]
  decide +kernel
def t197932 : CertTree := (.conflictDup 4 7 7 10)
theorem t197932_ok : checkTreeNode 11 72 13 [2,1,8,0,4,12,6,7,10,5] [] [] t197932 = true := by
  decide +kernel
def t197931 : CertTree := (.conflictDup 0 4 6 9)
theorem t197931_ok : checkTreeNode 11 72 13 [2,1,8,12,4,0,6,7,10,5] [] [] t197931 = true := by
  decide +kernel
def t197930 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t197930_ok : checkTreeNode 11 72 13 [2,1,8,0,4,0,6,7,10,5] [12] [] t197930 = true := by
  decide +kernel
def t197929 : CertTree := (.advance 6 8 t215377)
theorem t197929_ok : checkTreeNode 11 72 13 [2,1,8,0,4,10,6,7,12,5] [] [] t197929 = true := by
  dsimp only [t197929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215377_ok]
  decide +kernel
def t197928 : CertTree := (.conflictDup 0 4 5 8)
theorem t197928_ok : checkTreeNode 11 72 13 [2,1,8,12,4,10,6,7,0,5] [] [] t197928 = true := by
  decide +kernel
def t197927 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t197927_ok : checkTreeNode 11 72 13 [2,1,8,0,4,10,6,7,0,5] [12] [] t197927 = true := by
  decide +kernel
def t197926 : CertTree := (.conflictDup 1 3 8 10)
theorem t197926_ok : checkTreeNode 11 72 13 [2,1,12,7,4,10,6,9,8,5] [] [] t197926 = true := by
  decide +kernel
def t197925 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t197925_ok : checkTreeNode 11 72 13 [2,1,0,7,4,10,6,9,8,5] [12] [] t197925 = true := by
  decide +kernel
def t197924 : CertTree := (.branch false t215375 [(3,t215376)])
theorem t197924_ok : checkTreeNode 11 72 13 [2,1,7,0,4,12,6,11,9,5] [] [] t197924 = true := by
  dsimp only [t197924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215375_ok,t215376_ok]
  decide +kernel
def t197923 : CertTree := (.conflictDup 1 4 7 9)
theorem t197923_ok : checkTreeNode 11 72 13 [2,1,7,12,4,0,6,11,9,5] [] [] t197923 = true := by
  decide +kernel
def t197922 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t197922_ok : checkTreeNode 11 72 13 [2,1,7,0,4,0,6,11,9,5] [12] [] t197922 = true := by
  decide +kernel
def t197921 : CertTree := (.conflictDup 4 7 7 9)
theorem t197921_ok : checkTreeNode 11 72 13 [2,1,7,0,4,11,6,12,9,5] [] [] t197921 = true := by
  decide +kernel
def t197920 : CertTree := (.branch false t215373 [(7,t215374)])
theorem t197920_ok : checkTreeNode 11 72 13 [2,1,7,12,4,11,6,0,9,5] [] [] t197920 = true := by
  dsimp only [t197920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215373_ok,t215374_ok]
  decide +kernel
def t197919 : CertTree := (.dual 4 [(1,p 0x112107162906),(2,p 0x4210)] [])
theorem t197919_ok : checkTreeNode 11 72 13 [2,1,7,0,4,11,6,0,9,5] [12] [] t197919 = true := by
  decide +kernel
def t197918 : CertTree := (.conflictDup 4 6 8 10)
theorem t197918_ok : checkTreeNode 11 72 13 [2,1,7,0,4,12,6,9,11,5] [] [] t197918 = true := by
  decide +kernel
def t197917 : CertTree := (.conflictDup 3 5 8 10)
theorem t197917_ok : checkTreeNode 11 72 13 [2,1,7,12,4,0,6,9,11,5] [] [] t197917 = true := by
  decide +kernel
def t197916 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t197916_ok : checkTreeNode 11 72 13 [2,1,7,0,4,0,6,9,11,5] [12] [] t197916 = true := by
  decide +kernel
def t197915 : CertTree := (.advance 4 6 t215372)
theorem t197915_ok : checkTreeNode 11 72 13 [2,1,7,0,4,9,6,12,11,5] [] [] t197915 = true := by
  dsimp only [t197915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215372_ok]
  decide +kernel
def t197914 : CertTree := (.conflictDup 3 5 8 10)
theorem t197914_ok : checkTreeNode 11 72 13 [2,1,7,12,4,9,6,0,11,5] [] [] t197914 = true := by
  decide +kernel
def t197913 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t197913_ok : checkTreeNode 11 72 13 [2,1,7,0,4,9,6,0,11,5] [12] [] t197913 = true := by
  decide +kernel
def t197912 : CertTree := (.conflictDup 6 8 8 10)
theorem t197912_ok : checkTreeNode 11 72 13 [2,1,7,0,4,9,6,11,12,5] [] [] t197912 = true := by
  decide +kernel
def t197911 : CertTree := (.conflictDup 0 5 5 8)
theorem t197911_ok : checkTreeNode 11 72 13 [2,1,7,12,4,9,6,11,0,5] [] [] t197911 = true := by
  decide +kernel
def t197910 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t197910_ok : checkTreeNode 11 72 13 [2,1,7,0,4,9,6,11,0,5] [12] [] t197910 = true := by
  decide +kernel
def t197909 : CertTree := (.advance 8 10 t215371)
theorem t197909_ok : checkTreeNode 11 72 13 [2,1,0,7,4,6,9,12,8,5] [] [] t197909 = true := by
  dsimp only [t197909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215371_ok]
  decide +kernel
def t197908 : CertTree := (.conflictDup 1 3 8 10)
theorem t197908_ok : checkTreeNode 11 72 13 [2,1,12,7,4,6,9,0,8,5] [] [] t197908 = true := by
  decide +kernel
def t197907 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t197907_ok : checkTreeNode 11 72 13 [2,1,0,7,4,6,9,0,8,5] [12] [] t197907 = true := by
  decide +kernel
def t169975 : CertTree := (.advance 8 10 t197934)
theorem t169975_ok : checkTreeNode 11 72 12 [2,1,8,0,4,0,6,10,7,5] [] [] t169975 = true := by
  dsimp only [t169975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197934_ok]
  decide +kernel
def t169974 : CertTree := (.advance 8 10 t197933)
theorem t169974_ok : checkTreeNode 11 72 12 [2,1,8,0,4,10,6,0,7,5] [] [] t169974 = true := by
  dsimp only [t169974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197933_ok]
  decide +kernel
def t169973 : CertTree := (.branch false t197930 [(3,t197931),(5,t197932)])
theorem t169973_ok : checkTreeNode 11 72 12 [2,1,8,0,4,0,6,7,10,5] [] [] t169973 = true := by
  dsimp only [t169973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197930_ok,t197931_ok,t197932_ok]
  decide +kernel
def t169972 : CertTree := (.branch false t197927 [(3,t197928),(8,t197929)])
theorem t169972_ok : checkTreeNode 11 72 12 [2,1,8,0,4,10,6,7,0,5] [] [] t169972 = true := by
  dsimp only [t169972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197927_ok,t197928_ok,t197929_ok]
  decide +kernel
def t169971 : CertTree := (.branch false t197925 [(2,t197926)])
theorem t169971_ok : checkTreeNode 11 72 12 [2,1,0,7,4,10,6,9,8,5] [] [] t169971 = true := by
  dsimp only [t169971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197925_ok,t197926_ok]
  decide +kernel
def t169970 : CertTree := (.branch false t197922 [(3,t197923),(5,t197924)])
theorem t169970_ok : checkTreeNode 11 72 12 [2,1,7,0,4,0,6,11,9,5] [] [] t169970 = true := by
  dsimp only [t169970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197922_ok,t197923_ok,t197924_ok]
  decide +kernel
def t169969 : CertTree := (.branch false t197919 [(3,t197920),(7,t197921)])
theorem t169969_ok : checkTreeNode 11 72 12 [2,1,7,0,4,11,6,0,9,5] [] [] t169969 = true := by
  dsimp only [t169969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197919_ok,t197920_ok,t197921_ok]
  decide +kernel
def t169968 : CertTree := (.dual 4 [(1,p 0x1325071e398a)] [])
theorem t169968_ok : checkTreeNode 11 72 12 [2,1,7,11,4,0,6,0,9,5] [] [] t169968 = true := by
  decide +kernel
def t169967 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t169967_ok : checkTreeNode 11 72 12 [2,1,7,0,4,0,6,0,9,5] [11] [] t169967 = true := by
  decide +kernel
def t169966 : CertTree := (.branch false t197916 [(3,t197917),(5,t197918)])
theorem t169966_ok : checkTreeNode 11 72 12 [2,1,7,0,4,0,6,9,11,5] [] [] t169966 = true := by
  dsimp only [t169966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197916_ok,t197917_ok,t197918_ok]
  decide +kernel
def t169965 : CertTree := (.conflictDup 4 6 6 8)
theorem t169965_ok : checkTreeNode 11 72 12 [2,1,7,0,4,11,6,9,0,5] [] [] t169965 = true := by
  decide +kernel
def t169964 : CertTree := (.conflictDup 3 5 6 8)
theorem t169964_ok : checkTreeNode 11 72 12 [2,1,7,11,4,0,6,9,0,5] [] [] t169964 = true := by
  decide +kernel
def t169963 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t169963_ok : checkTreeNode 11 72 12 [2,1,7,0,4,0,6,9,0,5] [11] [] t169963 = true := by
  decide +kernel
def t169962 : CertTree := (.branch false t197913 [(3,t197914),(7,t197915)])
theorem t169962_ok : checkTreeNode 11 72 12 [2,1,7,0,4,9,6,0,11,5] [] [] t169962 = true := by
  dsimp only [t169962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197913_ok,t197914_ok,t197915_ok]
  decide +kernel
def t169961 : CertTree := (.branch false t197910 [(3,t197911),(8,t197912)])
theorem t169961_ok : checkTreeNode 11 72 12 [2,1,7,0,4,9,6,11,0,5] [] [] t169961 = true := by
  dsimp only [t169961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197910_ok,t197911_ok,t197912_ok]
  decide +kernel
def t169960 : CertTree := (.conflictDup 3 5 5 7)
theorem t169960_ok : checkTreeNode 11 72 12 [2,1,7,11,4,9,6,0,0,5] [] [] t169960 = true := by
  decide +kernel
def t169959 : CertTree := (.dual 30 [(1,p 0x555290714830841478c41852082902),(2,p 0x2aa94838841868a41842082102),(2,p 0x54a4202908),(1,p 0xa4a42108)] [])
theorem t169959_ok : checkTreeNode 11 72 12 [2,1,7,0,4,9,6,0,0,5] [11] [] t169959 = true := by
  decide +kernel
def t169958 : CertTree := (.conflictDup 3 6 6 8)
theorem t169958_ok : checkTreeNode 11 72 12 [2,1,0,9,4,6,11,8,7,5] [] [] t169958 = true := by
  decide +kernel
def t169957 : CertTree := (.conflictDup 1 3 8 10)
theorem t169957_ok : checkTreeNode 11 72 12 [2,1,11,9,4,6,0,8,7,5] [] [] t169957 = true := by
  decide +kernel
def t169956 : CertTree := (.dual 10000 [(3333,p 0x41ce1c318818c2),(3334,p 0x39ce)] [])
theorem t169956_ok : checkTreeNode 11 72 12 [2,1,0,9,4,6,0,8,7,5] [11] [] t169956 = true := by
  decide +kernel
def t169955 : CertTree := (.conflictDup 3 6 7 10)
theorem t169955_ok : checkTreeNode 11 72 12 [2,1,0,11,4,6,8,9,7,5] [] [] t169955 = true := by
  decide +kernel
def t169954 : CertTree := (.conflictDup 1 3 8 10)
theorem t169954_ok : checkTreeNode 11 72 12 [2,1,11,0,4,6,8,9,7,5] [] [] t169954 = true := by
  decide +kernel
def t169953 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t169953_ok : checkTreeNode 11 72 12 [2,1,0,0,4,6,8,9,7,5] [11] [] t169953 = true := by
  decide +kernel
def t169952 : CertTree := (.conflictDup 4 7 7 9)
theorem t169952_ok : checkTreeNode 11 72 12 [2,1,0,9,4,6,8,11,7,5] [] [] t169952 = true := by
  decide +kernel
def t169951 : CertTree := (.conflictDup 1 3 8 10)
theorem t169951_ok : checkTreeNode 11 72 12 [2,1,11,9,4,6,8,0,7,5] [] [] t169951 = true := by
  decide +kernel
def t169950 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t169950_ok : checkTreeNode 11 72 12 [2,1,0,9,4,6,8,0,7,5] [11] [] t169950 = true := by
  decide +kernel
def t169949 : CertTree := (.conflictDup 4 7 7 9)
theorem t169949_ok : checkTreeNode 11 72 12 [2,1,0,9,4,6,8,7,11,5] [] [] t169949 = true := by
  decide +kernel
def t169948 : CertTree := (.conflictDup 1 4 5 8)
theorem t169948_ok : checkTreeNode 11 72 12 [2,1,11,9,4,6,8,7,0,5] [] [] t169948 = true := by
  decide +kernel
def t169947 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t169947_ok : checkTreeNode 11 72 12 [2,1,0,9,4,6,8,7,0,5] [11] [] t169947 = true := by
  decide +kernel
def t169946 : CertTree := (.conflictDup 4 7 7 10)
theorem t169946_ok : checkTreeNode 11 72 12 [2,1,0,8,4,6,11,7,9,5] [] [] t169946 = true := by
  decide +kernel
def t169945 : CertTree := (.conflictDup 0 3 8 10)
theorem t169945_ok : checkTreeNode 11 72 12 [2,1,11,8,4,6,0,7,9,5] [] [] t169945 = true := by
  decide +kernel
def t169944 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t169944_ok : checkTreeNode 11 72 12 [2,1,0,8,4,6,0,7,9,5] [11] [] t169944 = true := by
  decide +kernel
def t169943 : CertTree := (.conflictDup 6 8 8 10)
theorem t169943_ok : checkTreeNode 11 72 12 [2,1,0,8,4,6,9,7,11,5] [] [] t169943 = true := by
  decide +kernel
def t169942 : CertTree := (.conflictDup 0 4 5 8)
theorem t169942_ok : checkTreeNode 11 72 12 [2,1,11,8,4,6,9,7,0,5] [] [] t169942 = true := by
  decide +kernel
def t169941 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t169941_ok : checkTreeNode 11 72 12 [2,1,0,8,4,6,9,7,0,5] [11] [] t169941 = true := by
  decide +kernel
def t169940 : CertTree := (.conflictDup 3 7 7 10)
theorem t169940_ok : checkTreeNode 11 72 12 [2,1,0,8,4,6,7,11,9,5] [] [] t169940 = true := by
  decide +kernel
def t169939 : CertTree := (.conflictDup 0 3 8 10)
theorem t169939_ok : checkTreeNode 11 72 12 [2,1,11,8,4,6,7,0,9,5] [] [] t169939 = true := by
  decide +kernel
def t169938 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t169938_ok : checkTreeNode 11 72 12 [2,1,0,8,4,6,7,0,9,5] [11] [] t169938 = true := by
  decide +kernel
def t169937 : CertTree := (.conflictDup 6 8 8 10)
theorem t169937_ok : checkTreeNode 11 72 12 [2,1,0,8,4,6,7,9,11,5] [] [] t169937 = true := by
  decide +kernel
def t169936 : CertTree := (.conflictDup 0 4 5 8)
theorem t169936_ok : checkTreeNode 11 72 12 [2,1,11,8,4,6,7,9,0,5] [] [] t169936 = true := by
  decide +kernel
def t169935 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t169935_ok : checkTreeNode 11 72 12 [2,1,0,8,4,6,7,9,0,5] [11] [] t169935 = true := by
  decide +kernel
def t169934 : CertTree := (.branch false t197907 [(2,t197908),(7,t197909)])
theorem t169934_ok : checkTreeNode 11 72 12 [2,1,0,7,4,6,9,0,8,5] [] [] t169934 = true := by
  dsimp only [t169934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197907_ok,t197908_ok,t197909_ok]
  decide +kernel
def t133434 : CertTree := (.conflictDup 4 7 7 10)
theorem t133434_ok : checkTreeNode 11 72 11 [2,1,0,9,4,10,6,8,7,5] [] [] t133434 = true := by
  decide +kernel
def t133433 : CertTree := (.conflictDup 1 4 7 10)
theorem t133433_ok : checkTreeNode 11 72 11 [2,1,10,9,4,0,6,8,7,5] [] [] t133433 = true := by
  decide +kernel
def t133432 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133432_ok : checkTreeNode 11 72 11 [2,1,0,9,4,0,6,8,7,5] [10] [] t133432 = true := by
  decide +kernel
def t133431 : CertTree := (.advance 0 3 t169975)
theorem t133431_ok : checkTreeNode 11 72 11 [2,1,8,0,4,0,6,10,7,5] [] [] t133431 = true := by
  dsimp only [t133431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169975_ok]
  decide +kernel
def t133430 : CertTree := (.advance 0 3 t169974)
theorem t133430_ok : checkTreeNode 11 72 11 [2,1,8,0,4,10,6,0,7,5] [] [] t133430 = true := by
  dsimp only [t133430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169974_ok]
  decide +kernel
def t133429 : CertTree := (.dual 16 [(1,p 0x2a520e3c73143188),(2,p 0x1525071e398a),(3,p 0x318c)] [])
theorem t133429_ok : checkTreeNode 11 72 11 [2,1,8,10,4,0,6,0,7,5] [] [] t133429 = true := by
  decide +kernel
def t133428 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t133428_ok : checkTreeNode 11 72 11 [2,1,8,0,4,0,6,0,7,5] [10] [] t133428 = true := by
  decide +kernel
def t133427 : CertTree := (.conflictDup 4 6 8 10)
theorem t133427_ok : checkTreeNode 11 72 11 [2,1,0,8,4,10,6,7,9,5] [] [] t133427 = true := by
  decide +kernel
def t133426 : CertTree := (.conflictDup 0 4 7 10)
theorem t133426_ok : checkTreeNode 11 72 11 [2,1,10,8,4,0,6,7,9,5] [] [] t133426 = true := by
  decide +kernel
def t133425 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133425_ok : checkTreeNode 11 72 11 [2,1,0,8,4,0,6,7,9,5] [10] [] t133425 = true := by
  decide +kernel
def t133424 : CertTree := (.advance 0 3 t169973)
theorem t133424_ok : checkTreeNode 11 72 11 [2,1,8,0,4,0,6,7,10,5] [] [] t133424 = true := by
  dsimp only [t133424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169973_ok]
  decide +kernel
def t133423 : CertTree := (.advance 0 3 t169972)
theorem t133423_ok : checkTreeNode 11 72 11 [2,1,8,0,4,10,6,7,0,5] [] [] t133423 = true := by
  dsimp only [t133423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169972_ok]
  decide +kernel
def t133422 : CertTree := (.dual 6 [(1,p 0x54a4a0524e4473143188)] [])
theorem t133422_ok : checkTreeNode 11 72 11 [2,1,8,10,4,0,6,7,0,5] [] [] t133422 = true := by
  decide +kernel
def t133421 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t133421_ok : checkTreeNode 11 72 11 [2,1,8,0,4,0,6,7,0,5] [10] [] t133421 = true := by
  decide +kernel
def t133420 : CertTree := (.conflictDup 3 6 7 9)
theorem t133420_ok : checkTreeNode 11 72 11 [2,1,0,8,4,7,6,10,9,5] [] [] t133420 = true := by
  decide +kernel
def t133419 : CertTree := (.conflictDup 0 3 5 7)
theorem t133419_ok : checkTreeNode 11 72 11 [2,1,10,8,4,7,6,0,9,5] [] [] t133419 = true := by
  decide +kernel
def t133418 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t133418_ok : checkTreeNode 11 72 11 [2,1,0,8,4,7,6,0,9,5] [10] [] t133418 = true := by
  decide +kernel
def t133417 : CertTree := (.conflictDup 6 8 8 10)
theorem t133417_ok : checkTreeNode 11 72 11 [2,1,0,8,4,7,6,9,10,5] [] [] t133417 = true := by
  decide +kernel
def t133416 : CertTree := (.conflictDup 2 5 5 8)
theorem t133416_ok : checkTreeNode 11 72 11 [2,1,10,8,4,7,6,9,0,5] [] [] t133416 = true := by
  decide +kernel
def t133415 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t133415_ok : checkTreeNode 11 72 11 [2,1,0,8,4,7,6,9,0,5] [10] [] t133415 = true := by
  decide +kernel
def t133414 : CertTree := (.advance 3 5 t169971)
theorem t133414_ok : checkTreeNode 11 72 11 [2,1,0,7,4,10,6,9,8,5] [] [] t133414 = true := by
  dsimp only [t133414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169971_ok]
  decide +kernel
def t133413 : CertTree := (.conflictDup 0 3 8 10)
theorem t133413_ok : checkTreeNode 11 72 11 [2,1,10,7,4,0,6,9,8,5] [] [] t133413 = true := by
  decide +kernel
def t133412 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133412_ok : checkTreeNode 11 72 11 [2,1,0,7,4,0,6,9,8,5] [10] [] t133412 = true := by
  decide +kernel
def t133411 : CertTree := (.conflictDup 5 7 8 10)
theorem t133411_ok : checkTreeNode 11 72 11 [2,1,0,7,4,9,6,8,10,5] [] [] t133411 = true := by
  decide +kernel
def t133410 : CertTree := (.conflictDup 0 3 4 6)
theorem t133410_ok : checkTreeNode 11 72 11 [2,1,10,7,4,9,6,8,0,5] [] [] t133410 = true := by
  decide +kernel
def t133409 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t133409_ok : checkTreeNode 11 72 11 [2,1,0,7,4,9,6,8,0,5] [10] [] t133409 = true := by
  decide +kernel
def t133408 : CertTree := (.conflictDup 6 8 8 10)
theorem t133408_ok : checkTreeNode 11 72 11 [2,1,0,7,4,8,6,9,10,5] [] [] t133408 = true := by
  decide +kernel
def t133407 : CertTree := (.conflictDup 1 4 4 7)
theorem t133407_ok : checkTreeNode 11 72 11 [2,1,10,7,4,8,6,9,0,5] [] [] t133407 = true := by
  decide +kernel
def t133406 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t133406_ok : checkTreeNode 11 72 11 [2,1,0,7,4,8,6,9,0,5] [10] [] t133406 = true := by
  decide +kernel
def t133405 : CertTree := (.branch false t169967 [(3,t169968),(5,t169969),(7,t169970)])
theorem t133405_ok : checkTreeNode 11 72 11 [2,1,7,0,4,0,6,0,9,5] [] [] t133405 = true := by
  dsimp only [t133405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169967_ok,t169968_ok,t169969_ok,t169970_ok]
  decide +kernel
def t133404 : CertTree := (.branch false t169963 [(3,t169964),(5,t169965),(8,t169966)])
theorem t133404_ok : checkTreeNode 11 72 11 [2,1,7,0,4,0,6,9,0,5] [] [] t133404 = true := by
  dsimp only [t133404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169963_ok,t169964_ok,t169965_ok,t169966_ok]
  decide +kernel
def t133403 : CertTree := (.branch false t169959 [(3,t169960),(7,t169961),(8,t169962)])
theorem t133403_ok : checkTreeNode 11 72 11 [2,1,7,0,4,9,6,0,0,5] [] [] t133403 = true := by
  dsimp only [t133403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169959_ok,t169960_ok,t169961_ok,t169962_ok]
  decide +kernel
def t133402 : CertTree := (.branch false t169956 [(2,t169957),(6,t169958)])
theorem t133402_ok : checkTreeNode 11 72 11 [2,1,0,9,4,6,0,8,7,5] [] [] t133402 = true := by
  dsimp only [t133402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169956_ok,t169957_ok,t169958_ok]
  decide +kernel
def t133401 : CertTree := (.branch false t169953 [(2,t169954),(3,t169955)])
theorem t133401_ok : checkTreeNode 11 72 11 [2,1,0,0,4,6,8,9,7,5] [] [] t133401 = true := by
  dsimp only [t133401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169953_ok,t169954_ok,t169955_ok]
  decide +kernel
def t133400 : CertTree := (.branch false t169950 [(2,t169951),(7,t169952)])
theorem t133400_ok : checkTreeNode 11 72 11 [2,1,0,9,4,6,8,0,7,5] [] [] t133400 = true := by
  dsimp only [t133400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169950_ok,t169951_ok,t169952_ok]
  decide +kernel
def t133399 : CertTree := (.branch false t169947 [(2,t169948),(8,t169949)])
theorem t133399_ok : checkTreeNode 11 72 11 [2,1,0,9,4,6,8,7,0,5] [] [] t133399 = true := by
  dsimp only [t133399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169947_ok,t169948_ok,t169949_ok]
  decide +kernel
def t133398 : CertTree := (.branch false t169944 [(2,t169945),(6,t169946)])
theorem t133398_ok : checkTreeNode 11 72 11 [2,1,0,8,4,6,0,7,9,5] [] [] t133398 = true := by
  dsimp only [t133398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169944_ok,t169945_ok,t169946_ok]
  decide +kernel
def t133397 : CertTree := (.branch false t169941 [(2,t169942),(8,t169943)])
theorem t133397_ok : checkTreeNode 11 72 11 [2,1,0,8,4,6,9,7,0,5] [] [] t133397 = true := by
  dsimp only [t133397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169941_ok,t169942_ok,t169943_ok]
  decide +kernel
def t133396 : CertTree := (.branch false t169938 [(2,t169939),(7,t169940)])
theorem t133396_ok : checkTreeNode 11 72 11 [2,1,0,8,4,6,7,0,9,5] [] [] t133396 = true := by
  dsimp only [t133396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169938_ok,t169939_ok,t169940_ok]
  decide +kernel
def t133395 : CertTree := (.branch false t169935 [(2,t169936),(8,t169937)])
theorem t133395_ok : checkTreeNode 11 72 11 [2,1,0,8,4,6,7,9,0,5] [] [] t133395 = true := by
  dsimp only [t133395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169935_ok,t169936_ok,t169937_ok]
  decide +kernel
def t133394 : CertTree := (.advance 3 5 t169934)
theorem t133394_ok : checkTreeNode 11 72 11 [2,1,0,7,4,6,9,0,8,5] [] [] t133394 = true := by
  dsimp only [t133394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169934_ok]
  decide +kernel
def t93881 : CertTree := (.conflictDup 5 7 7 9)
theorem t93881_ok : checkTreeNode 11 72 10 [2,1,0,0,4,9,6,8,7,5] [] [] t93881 = true := by
  decide +kernel
def t93880 : CertTree := (.branch false t133432 [(2,t133433),(5,t133434)])
theorem t93880_ok : checkTreeNode 11 72 10 [2,1,0,9,4,0,6,8,7,5] [] [] t93880 = true := by
  dsimp only [t93880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133432_ok,t133433_ok,t133434_ok]
  decide +kernel
def t93879 : CertTree := (.conflictDup 0 3 8 10)
theorem t93879_ok : checkTreeNode 11 72 10 [2,1,9,0,4,0,6,8,7,5] [] [] t93879 = true := by
  decide +kernel
def t93878 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t93878_ok : checkTreeNode 11 72 10 [2,1,0,0,4,0,6,8,7,5] [9] [] t93878 = true := by
  decide +kernel
def t93877 : CertTree := (.branch false t133428 [(3,t133429),(5,t133430),(7,t133431)])
theorem t93877_ok : checkTreeNode 11 72 10 [2,1,8,0,4,0,6,0,7,5] [] [] t93877 = true := by
  dsimp only [t93877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133428_ok,t133429_ok,t133430_ok,t133431_ok]
  decide +kernel
def t93876 : CertTree := (.conflictDup 5 7 8 10)
theorem t93876_ok : checkTreeNode 11 72 10 [2,1,0,0,4,8,6,7,9,5] [] [] t93876 = true := by
  decide +kernel
def t93875 : CertTree := (.conflictDup 3 5 6 8)
theorem t93875_ok : checkTreeNode 11 72 10 [2,1,0,9,4,8,6,7,0,5] [] [] t93875 = true := by
  decide +kernel
def t93874 : CertTree := (.conflictDup 0 3 4 6)
theorem t93874_ok : checkTreeNode 11 72 10 [2,1,9,0,4,8,6,7,0,5] [] [] t93874 = true := by
  decide +kernel
def t93873 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t93873_ok : checkTreeNode 11 72 10 [2,1,0,0,4,8,6,7,0,5] [9] [] t93873 = true := by
  decide +kernel
def t93872 : CertTree := (.branch false t133425 [(2,t133426),(5,t133427)])
theorem t93872_ok : checkTreeNode 11 72 10 [2,1,0,8,4,0,6,7,9,5] [] [] t93872 = true := by
  dsimp only [t93872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133425_ok,t133426_ok,t133427_ok]
  decide +kernel
def t93871 : CertTree := (.conflictDup 4 6 6 8)
theorem t93871_ok : checkTreeNode 11 72 10 [2,1,0,8,4,9,6,7,0,5] [] [] t93871 = true := by
  decide +kernel
def t93870 : CertTree := (.conflictDup 0 3 3 5)
theorem t93870_ok : checkTreeNode 11 72 10 [2,1,9,8,4,0,6,7,0,5] [] [] t93870 = true := by
  decide +kernel
def t93869 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t93869_ok : checkTreeNode 11 72 10 [2,1,0,8,4,0,6,7,0,5] [9] [] t93869 = true := by
  decide +kernel
def t93868 : CertTree := (.branch false t133421 [(3,t133422),(5,t133423),(8,t133424)])
theorem t93868_ok : checkTreeNode 11 72 10 [2,1,8,0,4,0,6,7,0,5] [] [] t93868 = true := by
  dsimp only [t93868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133421_ok,t133422_ok,t133423_ok,t133424_ok]
  decide +kernel
def t93867 : CertTree := (.conflictDup 6 8 8 10)
theorem t93867_ok : checkTreeNode 11 72 10 [2,1,0,0,4,7,6,8,9,5] [] [] t93867 = true := by
  decide +kernel
def t93866 : CertTree := (.conflictDup 3 5 5 7)
theorem t93866_ok : checkTreeNode 11 72 10 [2,1,0,9,4,7,6,8,0,5] [] [] t93866 = true := by
  decide +kernel
def t93865 : CertTree := (.dual 10000 [(3333,p 0xa4a42908),(3334,p 0x94a42108)] [])
theorem t93865_ok : checkTreeNode 11 72 10 [2,1,9,0,4,7,6,8,0,5] [] [] t93865 = true := by
  decide +kernel
def t93864 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t93864_ok : checkTreeNode 11 72 10 [2,1,0,0,4,7,6,8,0,5] [9] [] t93864 = true := by
  decide +kernel
def t93863 : CertTree := (.branch false t133418 [(2,t133419),(7,t133420)])
theorem t93863_ok : checkTreeNode 11 72 10 [2,1,0,8,4,7,6,0,9,5] [] [] t93863 = true := by
  dsimp only [t93863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133418_ok,t133419_ok,t133420_ok]
  decide +kernel
def t93862 : CertTree := (.branch false t133415 [(2,t133416),(8,t133417)])
theorem t93862_ok : checkTreeNode 11 72 10 [2,1,0,8,4,7,6,9,0,5] [] [] t93862 = true := by
  dsimp only [t93862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133415_ok,t133416_ok,t133417_ok]
  decide +kernel
def t93861 : CertTree := (.conflictDup 2 4 4 7)
theorem t93861_ok : checkTreeNode 11 72 10 [2,1,9,8,4,7,6,0,0,5] [] [] t93861 = true := by
  decide +kernel
def t93860 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t93860_ok : checkTreeNode 11 72 10 [2,1,0,8,4,7,6,0,0,5] [9] [] t93860 = true := by
  decide +kernel
def t93859 : CertTree := (.branch false t133412 [(2,t133413),(5,t133414)])
theorem t93859_ok : checkTreeNode 11 72 10 [2,1,0,7,4,0,6,9,8,5] [] [] t93859 = true := by
  dsimp only [t93859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133412_ok,t133413_ok,t133414_ok]
  decide +kernel
def t93858 : CertTree := (.conflictDup 4 6 8 10)
theorem t93858_ok : checkTreeNode 11 72 10 [2,1,0,7,4,9,6,0,8,5] [] [] t93858 = true := by
  decide +kernel
def t93857 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t93857_ok : checkTreeNode 11 72 10 [2,1,9,7,4,0,6,0,8,5] [] [] t93857 = true := by
  decide +kernel
def t93856 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t93856_ok : checkTreeNode 11 72 10 [2,1,0,7,4,0,6,0,8,5] [9] [] t93856 = true := by
  decide +kernel
def t93855 : CertTree := (.conflictDup 6 8 8 10)
theorem t93855_ok : checkTreeNode 11 72 10 [2,1,0,7,4,0,6,8,9,5] [] [] t93855 = true := by
  decide +kernel
def t93854 : CertTree := (.branch false t133409 [(2,t133410),(8,t133411)])
theorem t93854_ok : checkTreeNode 11 72 10 [2,1,0,7,4,9,6,8,0,5] [] [] t93854 = true := by
  dsimp only [t93854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133409_ok,t133410_ok,t133411_ok]
  decide +kernel
def t93853 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t93853_ok : checkTreeNode 11 72 10 [2,1,9,7,4,0,6,8,0,5] [] [] t93853 = true := by
  decide +kernel
def t93852 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t93852_ok : checkTreeNode 11 72 10 [2,1,0,7,4,0,6,8,0,5] [9] [] t93852 = true := by
  decide +kernel
def t93851 : CertTree := (.conflictDup 5 7 8 10)
theorem t93851_ok : checkTreeNode 11 72 10 [2,1,0,7,4,8,6,0,9,5] [] [] t93851 = true := by
  decide +kernel
def t93850 : CertTree := (.branch false t133406 [(2,t133407),(8,t133408)])
theorem t93850_ok : checkTreeNode 11 72 10 [2,1,0,7,4,8,6,9,0,5] [] [] t93850 = true := by
  dsimp only [t93850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133406_ok,t133407_ok,t133408_ok]
  decide +kernel
def t93849 : CertTree := (.conflictDup 0 3 4 6)
theorem t93849_ok : checkTreeNode 11 72 10 [2,1,9,7,4,8,6,0,0,5] [] [] t93849 = true := by
  decide +kernel
def t93848 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t93848_ok : checkTreeNode 11 72 10 [2,1,0,7,4,8,6,0,0,5] [9] [] t93848 = true := by
  decide +kernel
def t93847 : CertTree := (.advance 0 3 t133405)
theorem t93847_ok : checkTreeNode 11 72 10 [2,1,7,0,4,0,6,0,9,5] [] [] t93847 = true := by
  dsimp only [t93847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133405_ok]
  decide +kernel
def t93846 : CertTree := (.advance 0 3 t133404)
theorem t93846_ok : checkTreeNode 11 72 10 [2,1,7,0,4,0,6,9,0,5] [] [] t93846 = true := by
  dsimp only [t93846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133404_ok]
  decide +kernel
def t93845 : CertTree := (.advance 0 3 t133403)
theorem t93845_ok : checkTreeNode 11 72 10 [2,1,7,0,4,9,6,0,0,5] [] [] t93845 = true := by
  dsimp only [t93845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133403_ok]
  decide +kernel
def t93844 : CertTree := (.dual 10001 [(833,p 0xaaa520e4473143988),(834,p 0xaaa4a0e3c73143188)] [])
theorem t93844_ok : checkTreeNode 11 72 10 [2,1,7,9,4,0,6,0,0,5] [] [] t93844 = true := by
  decide +kernel
def t93843 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t93843_ok : checkTreeNode 11 72 10 [2,1,7,0,4,0,6,0,0,5] [9] [] t93843 = true := by
  decide +kernel
def t93842 : CertTree := (.conflictDup 5 7 7 9)
theorem t93842_ok : checkTreeNode 11 72 10 [2,1,0,0,4,6,9,8,7,5] [] [] t93842 = true := by
  decide +kernel
def t93841 : CertTree := (.advance 4 6 t133402)
theorem t93841_ok : checkTreeNode 11 72 10 [2,1,0,9,4,6,0,8,7,5] [] [] t93841 = true := by
  dsimp only [t93841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133402_ok]
  decide +kernel
def t93840 : CertTree := (.conflictDup 0 3 8 10)
theorem t93840_ok : checkTreeNode 11 72 10 [2,1,9,0,4,6,0,8,7,5] [] [] t93840 = true := by
  decide +kernel
def t93839 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t93839_ok : checkTreeNode 11 72 10 [2,1,0,0,4,6,0,8,7,5] [9] [] t93839 = true := by
  decide +kernel
def t93838 : CertTree := (.advance 4 6 t133401)
theorem t93838_ok : checkTreeNode 11 72 10 [2,1,0,0,4,6,8,9,7,5] [] [] t93838 = true := by
  dsimp only [t93838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133401_ok]
  decide +kernel
def t93837 : CertTree := (.advance 4 6 t133400)
theorem t93837_ok : checkTreeNode 11 72 10 [2,1,0,9,4,6,8,0,7,5] [] [] t93837 = true := by
  dsimp only [t93837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133400_ok]
  decide +kernel
def t93836 : CertTree := (.conflictDup 0 3 8 10)
theorem t93836_ok : checkTreeNode 11 72 10 [2,1,9,0,4,6,8,0,7,5] [] [] t93836 = true := by
  decide +kernel
def t93835 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t93835_ok : checkTreeNode 11 72 10 [2,1,0,0,4,6,8,0,7,5] [9] [] t93835 = true := by
  decide +kernel
def t93834 : CertTree := (.conflictDup 5 7 7 9)
theorem t93834_ok : checkTreeNode 11 72 10 [2,1,0,0,4,6,9,7,8,5] [] [] t93834 = true := by
  decide +kernel
def t93833 : CertTree := (.conflictDup 3 5 8 10)
theorem t93833_ok : checkTreeNode 11 72 10 [2,1,0,9,4,6,0,7,8,5] [] [] t93833 = true := by
  decide +kernel
def t93832 : CertTree := (.conflictDup 1 3 4 6)
theorem t93832_ok : checkTreeNode 11 72 10 [2,1,9,0,4,6,0,7,8,5] [] [] t93832 = true := by
  decide +kernel
def t93831 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t93831_ok : checkTreeNode 11 72 10 [2,1,0,0,4,6,0,7,8,5] [9] [] t93831 = true := by
  decide +kernel
def t93830 : CertTree := (.conflictDup 5 7 8 10)
theorem t93830_ok : checkTreeNode 11 72 10 [2,1,0,0,4,6,8,7,9,5] [] [] t93830 = true := by
  decide +kernel
def t93829 : CertTree := (.advance 4 6 t133399)
theorem t93829_ok : checkTreeNode 11 72 10 [2,1,0,9,4,6,8,7,0,5] [] [] t93829 = true := by
  dsimp only [t93829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133399_ok]
  decide +kernel
def t93828 : CertTree := (.conflictDup 1 3 4 6)
theorem t93828_ok : checkTreeNode 11 72 10 [2,1,9,0,4,6,8,7,0,5] [] [] t93828 = true := by
  decide +kernel
def t93827 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t93827_ok : checkTreeNode 11 72 10 [2,1,0,0,4,6,8,7,0,5] [9] [] t93827 = true := by
  decide +kernel
def t93826 : CertTree := (.advance 4 6 t133398)
theorem t93826_ok : checkTreeNode 11 72 10 [2,1,0,8,4,6,0,7,9,5] [] [] t93826 = true := by
  dsimp only [t93826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133398_ok]
  decide +kernel
def t93825 : CertTree := (.advance 4 6 t133397)
theorem t93825_ok : checkTreeNode 11 72 10 [2,1,0,8,4,6,9,7,0,5] [] [] t93825 = true := by
  dsimp only [t93825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133397_ok]
  decide +kernel
def t93824 : CertTree := (.conflictDup 1 3 4 6)
theorem t93824_ok : checkTreeNode 11 72 10 [2,1,9,8,4,6,0,7,0,5] [] [] t93824 = true := by
  decide +kernel
def t93823 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t93823_ok : checkTreeNode 11 72 10 [2,1,0,8,4,6,0,7,0,5] [9] [] t93823 = true := by
  decide +kernel
def t93822 : CertTree := (.conflictDup 4 7 7 9)
theorem t93822_ok : checkTreeNode 11 72 10 [2,1,0,0,4,6,7,8,9,5] [] [] t93822 = true := by
  decide +kernel
def t93821 : CertTree := (.conflictDup 3 5 5 7)
theorem t93821_ok : checkTreeNode 11 72 10 [2,1,0,9,4,6,7,8,0,5] [] [] t93821 = true := by
  decide +kernel
def t93820 : CertTree := (.conflictDup 1 3 4 6)
theorem t93820_ok : checkTreeNode 11 72 10 [2,1,9,0,4,6,7,8,0,5] [] [] t93820 = true := by
  decide +kernel
def t93819 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t93819_ok : checkTreeNode 11 72 10 [2,1,0,0,4,6,7,8,0,5] [9] [] t93819 = true := by
  decide +kernel
def t93818 : CertTree := (.advance 4 6 t133396)
theorem t93818_ok : checkTreeNode 11 72 10 [2,1,0,8,4,6,7,0,9,5] [] [] t93818 = true := by
  dsimp only [t93818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133396_ok]
  decide +kernel
def t93817 : CertTree := (.advance 4 6 t133395)
theorem t93817_ok : checkTreeNode 11 72 10 [2,1,0,8,4,6,7,9,0,5] [] [] t93817 = true := by
  dsimp only [t93817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133395_ok]
  decide +kernel
def t93816 : CertTree := (.conflictDup 2 4 4 7)
theorem t93816_ok : checkTreeNode 11 72 10 [2,1,9,8,4,6,7,0,0,5] [] [] t93816 = true := by
  decide +kernel
def t93815 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t93815_ok : checkTreeNode 11 72 10 [2,1,0,8,4,6,7,0,0,5] [9] [] t93815 = true := by
  decide +kernel
def t93814 : CertTree := (.conflictDup 3 6 7 9)
theorem t93814_ok : checkTreeNode 11 72 10 [2,1,0,7,4,6,0,9,8,5] [] [] t93814 = true := by
  decide +kernel
def t93813 : CertTree := (.advance 4 6 t133394)
theorem t93813_ok : checkTreeNode 11 72 10 [2,1,0,7,4,6,9,0,8,5] [] [] t93813 = true := by
  dsimp only [t93813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133394_ok]
  decide +kernel
def t93812 : CertTree := (.conflictDup 1 3 4 6)
theorem t93812_ok : checkTreeNode 11 72 10 [2,1,9,7,4,6,0,0,8,5] [] [] t93812 = true := by
  decide +kernel
def t93811 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t93811_ok : checkTreeNode 11 72 10 [2,1,0,7,4,6,0,0,8,5] [9] [] t93811 = true := by
  decide +kernel
def t93810 : CertTree := (.conflictDup 3 6 7 9)
theorem t93810_ok : checkTreeNode 11 72 10 [2,1,0,7,4,6,0,8,9,5] [] [] t93810 = true := by
  decide +kernel
def t93809 : CertTree := (.conflictDup 3 6 6 8)
theorem t93809_ok : checkTreeNode 11 72 10 [2,1,0,7,4,6,9,8,0,5] [] [] t93809 = true := by
  decide +kernel
def t93808 : CertTree := (.conflictDup 1 3 4 6)
theorem t93808_ok : checkTreeNode 11 72 10 [2,1,9,7,4,6,0,8,0,5] [] [] t93808 = true := by
  decide +kernel
def t93807 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t93807_ok : checkTreeNode 11 72 10 [2,1,0,7,4,6,0,8,0,5] [9] [] t93807 = true := by
  decide +kernel
def t93806 : CertTree := (.conflictDup 5 7 8 10)
theorem t93806_ok : checkTreeNode 11 72 10 [2,1,0,7,4,6,8,0,9,5] [] [] t93806 = true := by
  decide +kernel
def t93805 : CertTree := (.conflictDup 3 6 6 8)
theorem t93805_ok : checkTreeNode 11 72 10 [2,1,0,7,4,6,8,9,0,5] [] [] t93805 = true := by
  decide +kernel
def t93804 : CertTree := (.conflictDup 1 3 4 6)
theorem t93804_ok : checkTreeNode 11 72 10 [2,1,9,7,4,6,8,0,0,5] [] [] t93804 = true := by
  decide +kernel
def t93803 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t93803_ok : checkTreeNode 11 72 10 [2,1,0,7,4,6,8,0,0,5] [9] [] t93803 = true := by
  decide +kernel
def t56953 : CertTree := (.branch false t93878 [(2,t93879),(3,t93880),(5,t93881)])
theorem t56953_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,6,8,7,5] [] [] t56953 = true := by
  dsimp only [t56953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93878_ok,t93879_ok,t93880_ok,t93881_ok]
  decide +kernel
def t56952 : CertTree := (.conflictDup 4 6 8 10)
theorem t56952_ok : checkTreeNode 11 72 9 [2,1,0,0,4,8,6,0,7,5] [] [] t56952 = true := by
  decide +kernel
def t56951 : CertTree := (.conflictDup 3 5 8 10)
theorem t56951_ok : checkTreeNode 11 72 9 [2,1,0,8,4,0,6,0,7,5] [] [] t56951 = true := by
  decide +kernel
def t56950 : CertTree := (.advance 1 3 t93877)
theorem t56950_ok : checkTreeNode 11 72 9 [2,1,8,0,4,0,6,0,7,5] [] [] t56950 = true := by
  dsimp only [t56950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93877_ok]
  decide +kernel
def t56949 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t56949_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,6,0,7,5] [8] [] t56949 = true := by
  decide +kernel
def t56948 : CertTree := (.conflictDup 6 8 8 10)
theorem t56948_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,6,7,8,5] [] [] t56948 = true := by
  decide +kernel
def t56947 : CertTree := (.branch false t93873 [(2,t93874),(3,t93875),(8,t93876)])
theorem t56947_ok : checkTreeNode 11 72 9 [2,1,0,0,4,8,6,7,0,5] [] [] t56947 = true := by
  dsimp only [t56947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93873_ok,t93874_ok,t93875_ok,t93876_ok]
  decide +kernel
def t56946 : CertTree := (.branch false t93869 [(2,t93870),(5,t93871),(8,t93872)])
theorem t56946_ok : checkTreeNode 11 72 9 [2,1,0,8,4,0,6,7,0,5] [] [] t56946 = true := by
  dsimp only [t56946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93869_ok,t93870_ok,t93871_ok,t93872_ok]
  decide +kernel
def t56945 : CertTree := (.advance 1 3 t93868)
theorem t56945_ok : checkTreeNode 11 72 9 [2,1,8,0,4,0,6,7,0,5] [] [] t56945 = true := by
  dsimp only [t56945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93868_ok]
  decide +kernel
def t56944 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t56944_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,6,7,0,5] [8] [] t56944 = true := by
  decide +kernel
def t56943 : CertTree := (.conflictDup 5 7 8 10)
theorem t56943_ok : checkTreeNode 11 72 9 [2,1,0,0,4,7,6,0,8,5] [] [] t56943 = true := by
  decide +kernel
def t56942 : CertTree := (.branch false t93864 [(2,t93865),(3,t93866),(8,t93867)])
theorem t56942_ok : checkTreeNode 11 72 9 [2,1,0,0,4,7,6,8,0,5] [] [] t56942 = true := by
  dsimp only [t56942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93864_ok,t93865_ok,t93866_ok,t93867_ok]
  decide +kernel
def t56941 : CertTree := (.branch false t93860 [(2,t93861),(7,t93862),(8,t93863)])
theorem t56941_ok : checkTreeNode 11 72 9 [2,1,0,8,4,7,6,0,0,5] [] [] t56941 = true := by
  dsimp only [t56941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93860_ok,t93861_ok,t93862_ok,t93863_ok]
  decide +kernel
def t56940 : CertTree := (.conflictDup 0 3 4 6)
theorem t56940_ok : checkTreeNode 11 72 9 [2,1,8,0,4,7,6,0,0,5] [] [] t56940 = true := by
  decide +kernel
def t56939 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t56939_ok : checkTreeNode 11 72 9 [2,1,0,0,4,7,6,0,0,5] [8] [] t56939 = true := by
  decide +kernel
def t56938 : CertTree := (.branch false t93856 [(2,t93857),(5,t93858),(7,t93859)])
theorem t56938_ok : checkTreeNode 11 72 9 [2,1,0,7,4,0,6,0,8,5] [] [] t56938 = true := by
  dsimp only [t56938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93856_ok,t93857_ok,t93858_ok,t93859_ok]
  decide +kernel
def t56937 : CertTree := (.branch false t93852 [(2,t93853),(5,t93854),(8,t93855)])
theorem t56937_ok : checkTreeNode 11 72 9 [2,1,0,7,4,0,6,8,0,5] [] [] t56937 = true := by
  dsimp only [t56937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93852_ok,t93853_ok,t93854_ok,t93855_ok]
  decide +kernel
def t56936 : CertTree := (.branch false t93848 [(2,t93849),(7,t93850),(8,t93851)])
theorem t56936_ok : checkTreeNode 11 72 9 [2,1,0,7,4,8,6,0,0,5] [] [] t56936 = true := by
  dsimp only [t56936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93848_ok,t93849_ok,t93850_ok,t93851_ok]
  decide +kernel
def t56935 : CertTree := (.conflictDup 0 3 3 5)
theorem t56935_ok : checkTreeNode 11 72 9 [2,1,8,7,4,0,6,0,0,5] [] [] t56935 = true := by
  decide +kernel
def t56934 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t56934_ok : checkTreeNode 11 72 9 [2,1,0,7,4,0,6,0,0,5] [8] [] t56934 = true := by
  decide +kernel
def t56933 : CertTree := (.branch false t93843 [(3,t93844),(5,t93845),(7,t93846),(8,t93847)])
theorem t56933_ok : checkTreeNode 11 72 9 [2,1,7,0,4,0,6,0,0,5] [] [] t56933 = true := by
  dsimp only [t56933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93843_ok,t93844_ok,t93845_ok,t93846_ok,t93847_ok]
  decide +kernel
def t56932 : CertTree := (.branch false t93839 [(2,t93840),(3,t93841),(6,t93842)])
theorem t56932_ok : checkTreeNode 11 72 9 [2,1,0,0,4,6,0,8,7,5] [] [] t56932 = true := by
  dsimp only [t56932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93839_ok,t93840_ok,t93841_ok,t93842_ok]
  decide +kernel
def t56931 : CertTree := (.branch false t93835 [(2,t93836),(3,t93837),(7,t93838)])
theorem t56931_ok : checkTreeNode 11 72 9 [2,1,0,0,4,6,8,0,7,5] [] [] t56931 = true := by
  dsimp only [t56931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93835_ok,t93836_ok,t93837_ok,t93838_ok]
  decide +kernel
def t56930 : CertTree := (.conflictDup 3 5 8 10)
theorem t56930_ok : checkTreeNode 11 72 9 [2,1,0,8,4,6,0,0,7,5] [] [] t56930 = true := by
  decide +kernel
def t56929 : CertTree := (.dual 2 [(1,p 0x4c739c2108),(1,p 0x739c2108)] [])
theorem t56929_ok : checkTreeNode 11 72 9 [2,1,8,0,4,6,0,0,7,5] [] [] t56929 = true := by
  decide +kernel
def t56928 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t56928_ok : checkTreeNode 11 72 9 [2,1,0,0,4,6,0,0,7,5] [8] [] t56928 = true := by
  decide +kernel
def t56927 : CertTree := (.branch false t93831 [(2,t93832),(3,t93833),(6,t93834)])
theorem t56927_ok : checkTreeNode 11 72 9 [2,1,0,0,4,6,0,7,8,5] [] [] t56927 = true := by
  dsimp only [t56927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93831_ok,t93832_ok,t93833_ok,t93834_ok]
  decide +kernel
def t56926 : CertTree := (.branch false t93827 [(2,t93828),(3,t93829),(8,t93830)])
theorem t56926_ok : checkTreeNode 11 72 9 [2,1,0,0,4,6,8,7,0,5] [] [] t56926 = true := by
  dsimp only [t56926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93827_ok,t93828_ok,t93829_ok,t93830_ok]
  decide +kernel
def t56925 : CertTree := (.branch false t93823 [(2,t93824),(6,t93825),(8,t93826)])
theorem t56925_ok : checkTreeNode 11 72 9 [2,1,0,8,4,6,0,7,0,5] [] [] t56925 = true := by
  dsimp only [t56925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93823_ok,t93824_ok,t93825_ok,t93826_ok]
  decide +kernel
def t56924 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t56924_ok : checkTreeNode 11 72 9 [2,1,8,0,4,6,0,7,0,5] [] [] t56924 = true := by
  decide +kernel
def t56923 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t56923_ok : checkTreeNode 11 72 9 [2,1,0,0,4,6,0,7,0,5] [8] [] t56923 = true := by
  decide +kernel
def t56922 : CertTree := (.conflictDup 5 7 8 10)
theorem t56922_ok : checkTreeNode 11 72 9 [2,1,0,0,4,6,7,0,8,5] [] [] t56922 = true := by
  decide +kernel
def t56921 : CertTree := (.branch false t93819 [(2,t93820),(3,t93821),(8,t93822)])
theorem t56921_ok : checkTreeNode 11 72 9 [2,1,0,0,4,6,7,8,0,5] [] [] t56921 = true := by
  dsimp only [t56921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93819_ok,t93820_ok,t93821_ok,t93822_ok]
  decide +kernel
def t56920 : CertTree := (.branch false t93815 [(2,t93816),(7,t93817),(8,t93818)])
theorem t56920_ok : checkTreeNode 11 72 9 [2,1,0,8,4,6,7,0,0,5] [] [] t56920 = true := by
  dsimp only [t56920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93815_ok,t93816_ok,t93817_ok,t93818_ok]
  decide +kernel
def t56919 : CertTree := (.dual 2 [(1,p 0x5484202108),(1,p 0x84202108)] [])
theorem t56919_ok : checkTreeNode 11 72 9 [2,1,8,0,4,6,7,0,0,5] [] [] t56919 = true := by
  decide +kernel
def t56918 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t56918_ok : checkTreeNode 11 72 9 [2,1,0,0,4,6,7,0,0,5] [8] [] t56918 = true := by
  decide +kernel
def t56917 : CertTree := (.branch false t93811 [(2,t93812),(6,t93813),(7,t93814)])
theorem t56917_ok : checkTreeNode 11 72 9 [2,1,0,7,4,6,0,0,8,5] [] [] t56917 = true := by
  dsimp only [t56917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93811_ok,t93812_ok,t93813_ok,t93814_ok]
  decide +kernel
def t56916 : CertTree := (.branch false t93807 [(2,t93808),(6,t93809),(8,t93810)])
theorem t56916_ok : checkTreeNode 11 72 9 [2,1,0,7,4,6,0,8,0,5] [] [] t56916 = true := by
  dsimp only [t56916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93807_ok,t93808_ok,t93809_ok,t93810_ok]
  decide +kernel
def t56915 : CertTree := (.branch false t93803 [(2,t93804),(7,t93805),(8,t93806)])
theorem t56915_ok : checkTreeNode 11 72 9 [2,1,0,7,4,6,8,0,0,5] [] [] t56915 = true := by
  dsimp only [t56915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93803_ok,t93804_ok,t93805_ok,t93806_ok]
  decide +kernel
def t56914 : CertTree := (.conflictDup 0 3 3 5)
theorem t56914_ok : checkTreeNode 11 72 9 [2,1,8,7,4,6,0,0,0,5] [] [] t56914 = true := by
  decide +kernel
def t56913 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t56913_ok : checkTreeNode 11 72 9 [2,1,0,7,4,6,0,0,0,5] [8] [] t56913 = true := by
  decide +kernel
def t29267 : CertTree := (.branch false t56949 [(2,t56950),(3,t56951),(5,t56952),(7,t56953)])
theorem t29267_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,6,0,7,5] [] [] t29267 = true := by
  dsimp only [t29267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56949_ok,t56950_ok,t56951_ok,t56952_ok,t56953_ok]
  decide +kernel
def t29266 : CertTree := (.branch false t56944 [(2,t56945),(3,t56946),(5,t56947),(8,t56948)])
theorem t29266_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,6,7,0,5] [] [] t29266 = true := by
  dsimp only [t29266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56944_ok,t56945_ok,t56946_ok,t56947_ok,t56948_ok]
  decide +kernel
def t29265 : CertTree := (.branch false t56939 [(2,t56940),(3,t56941),(7,t56942),(8,t56943)])
theorem t29265_ok : checkTreeNode 11 72 8 [2,1,0,0,4,7,6,0,0,5] [] [] t29265 = true := by
  dsimp only [t29265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56939_ok,t56940_ok,t56941_ok,t56942_ok,t56943_ok]
  decide +kernel
def t29264 : CertTree := (.branch false t56934 [(2,t56935),(5,t56936),(7,t56937),(8,t56938)])
theorem t29264_ok : checkTreeNode 11 72 8 [2,1,0,7,4,0,6,0,0,5] [] [] t29264 = true := by
  dsimp only [t29264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56934_ok,t56935_ok,t56936_ok,t56937_ok,t56938_ok]
  decide +kernel
def t29263 : CertTree := (.advance 1 3 t56933)
theorem t29263_ok : checkTreeNode 11 72 8 [2,1,7,0,4,0,6,0,0,5] [] [] t29263 = true := by
  dsimp only [t29263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56933_ok]
  decide +kernel
def t29262 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t29262_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,6,0,0,5] [7] [] t29262 = true := by
  decide +kernel
def t29261 : CertTree := (.branch false t56928 [(2,t56929),(3,t56930),(6,t56931),(7,t56932)])
theorem t29261_ok : checkTreeNode 11 72 8 [2,1,0,0,4,6,0,0,7,5] [] [] t29261 = true := by
  dsimp only [t29261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56928_ok,t56929_ok,t56930_ok,t56931_ok,t56932_ok]
  decide +kernel
def t29260 : CertTree := (.branch false t56923 [(2,t56924),(3,t56925),(6,t56926),(8,t56927)])
theorem t29260_ok : checkTreeNode 11 72 8 [2,1,0,0,4,6,0,7,0,5] [] [] t29260 = true := by
  dsimp only [t29260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56923_ok,t56924_ok,t56925_ok,t56926_ok,t56927_ok]
  decide +kernel
def t29259 : CertTree := (.branch false t56918 [(2,t56919),(3,t56920),(7,t56921),(8,t56922)])
theorem t29259_ok : checkTreeNode 11 72 8 [2,1,0,0,4,6,7,0,0,5] [] [] t29259 = true := by
  dsimp only [t29259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56918_ok,t56919_ok,t56920_ok,t56921_ok,t56922_ok]
  decide +kernel
def t29258 : CertTree := (.branch false t56913 [(2,t56914),(6,t56915),(7,t56916),(8,t56917)])
theorem t29258_ok : checkTreeNode 11 72 8 [2,1,0,7,4,6,0,0,0,5] [] [] t29258 = true := by
  dsimp only [t29258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56913_ok,t56914_ok,t56915_ok,t56916_ok,t56917_ok]
  decide +kernel
def t29257 : CertTree := (.conflictDup 0 3 4 6)
theorem t29257_ok : checkTreeNode 11 72 8 [2,1,7,0,4,6,0,0,0,5] [] [] t29257 = true := by
  decide +kernel
def t29256 : CertTree := (.dual 30 [(1,p 0x1555528e610728f34518828c2),(2,p 0x1555520e60e728d2c418820c2),(2,p 0xaaa78e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t29256_ok : checkTreeNode 11 72 8 [2,1,0,0,4,6,0,0,0,5] [7] [] t29256 = true := by
  decide +kernel
def t12169 : CertTree := (.branch false t29262 [(2,t29263),(3,t29264),(5,t29265),(7,t29266),(8,t29267)])
theorem t12169_ok : checkTreeNode 11 72 7 [2,1,0,0,4,0,6,0,0,5] [] [] t12169 = true := by
  dsimp only [t12169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29262_ok,t29263_ok,t29264_ok,t29265_ok,t29266_ok,t29267_ok]
  decide +kernel
def t12168 : CertTree := (.branch false t29256 [(2,t29257),(3,t29258),(6,t29259),(7,t29260),(8,t29261)])
theorem t12168_ok : checkTreeNode 11 72 7 [2,1,0,0,4,6,0,0,0,5] [] [] t12168 = true := by
  dsimp only [t12168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29256_ok,t29257_ok,t29258_ok,t29259_ok,t29260_ok,t29261_ok]
  decide +kernel
end Pure11L72
