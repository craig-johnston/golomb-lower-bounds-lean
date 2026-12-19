import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t206215 : CertTree := (.conflictDup 5 7 7 10)
theorem t206215_ok : checkTreeNode 11 72 13 [2,7,4,0,1,12,6,10,5,3] [] [] t206215 = true := by
  decide +kernel
def t206214 : CertTree := (.conflictDup 1 5 6 10)
theorem t206214_ok : checkTreeNode 11 72 13 [2,7,4,12,1,0,6,10,5,3] [] [] t206214 = true := by
  decide +kernel
def t206213 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t206213_ok : checkTreeNode 11 72 13 [2,7,4,0,1,0,6,10,5,3] [12] [] t206213 = true := by
  decide +kernel
def t206212 : CertTree := (.conflictDup 4 7 7 9)
theorem t206212_ok : checkTreeNode 11 72 13 [2,9,4,0,1,6,10,12,5,3] [] [] t206212 = true := by
  decide +kernel
def t206211 : CertTree := (.conflictDup 2 4 5 7)
theorem t206211_ok : checkTreeNode 11 72 13 [2,9,4,12,1,6,10,0,5,3] [] [] t206211 = true := by
  decide +kernel
def t206210 : CertTree := (.dual 3 [(1,p 0x2908162106)] [])
theorem t206210_ok : checkTreeNode 11 72 13 [2,9,4,0,1,6,10,0,5,3] [12] [] t206210 = true := by
  decide +kernel
def t206209 : CertTree := (.conflictDup 5 7 8 10)
theorem t206209_ok : checkTreeNode 11 72 13 [2,7,4,0,1,5,10,8,12,3] [] [] t206209 = true := by
  decide +kernel
def t206208 : CertTree := (.conflictDup 3 6 6 8)
theorem t206208_ok : checkTreeNode 11 72 13 [2,7,4,12,1,5,10,8,0,3] [] [] t206208 = true := by
  decide +kernel
def t206207 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t206207_ok : checkTreeNode 11 72 13 [2,7,4,0,1,5,10,8,0,3] [12] [] t206207 = true := by
  decide +kernel
def t206206 : CertTree := (.conflictDup 4 6 8 10)
theorem t206206_ok : checkTreeNode 11 72 13 [2,5,4,0,1,12,8,6,10,3] [] [] t206206 = true := by
  decide +kernel
def t206205 : CertTree := (.conflictDup 3 5 8 10)
theorem t206205_ok : checkTreeNode 11 72 13 [2,5,4,12,1,0,8,6,10,3] [] [] t206205 = true := by
  decide +kernel
def t206204 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t206204_ok : checkTreeNode 11 72 13 [2,5,4,0,1,0,8,6,10,3] [12] [] t206204 = true := by
  decide +kernel
def t206203 : CertTree := (.conflictDup 4 6 8 10)
theorem t206203_ok : checkTreeNode 11 72 13 [2,5,4,0,1,12,6,8,10,3] [] [] t206203 = true := by
  decide +kernel
def t206202 : CertTree := (.conflictDup 3 5 8 10)
theorem t206202_ok : checkTreeNode 11 72 13 [2,5,4,12,1,0,6,8,10,3] [] [] t206202 = true := by
  decide +kernel
def t206201 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t206201_ok : checkTreeNode 11 72 13 [2,5,4,0,1,0,6,8,10,3] [12] [] t206201 = true := by
  decide +kernel
def t181431 : CertTree := (.branch false t206213 [(3,t206214),(5,t206215)])
theorem t181431_ok : checkTreeNode 11 72 12 [2,7,4,0,1,0,6,10,5,3] [] [] t181431 = true := by
  dsimp only [t181431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206213_ok,t206214_ok,t206215_ok]
  decide +kernel
def t181430 : CertTree := (.branch false t206210 [(3,t206211),(7,t206212)])
theorem t181430_ok : checkTreeNode 11 72 12 [2,9,4,0,1,6,10,0,5,3] [] [] t181430 = true := by
  dsimp only [t181430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206210_ok,t206211_ok,t206212_ok]
  decide +kernel
def t181429 : CertTree := (.conflictDup 2 5 7 9)
theorem t181429_ok : checkTreeNode 11 72 12 [2,0,4,11,1,5,8,9,7,3] [] [] t181429 = true := by
  decide +kernel
def t181428 : CertTree := (.conflictDup 0 3 6 8)
theorem t181428_ok : checkTreeNode 11 72 12 [2,11,4,0,1,5,8,9,7,3] [] [] t181428 = true := by
  decide +kernel
def t181427 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t181427_ok : checkTreeNode 11 72 12 [2,0,4,0,1,5,8,9,7,3] [11] [] t181427 = true := by
  decide +kernel
def t181426 : CertTree := (.branch false t206207 [(3,t206208),(8,t206209)])
theorem t181426_ok : checkTreeNode 11 72 12 [2,7,4,0,1,5,10,8,0,3] [] [] t181426 = true := by
  dsimp only [t181426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206207_ok,t206208_ok,t206209_ok]
  decide +kernel
def t181425 : CertTree := (.branch false t206204 [(3,t206205),(5,t206206)])
theorem t181425_ok : checkTreeNode 11 72 12 [2,5,4,0,1,0,8,6,10,3] [] [] t181425 = true := by
  dsimp only [t181425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206204_ok,t206205_ok,t206206_ok]
  decide +kernel
def t181424 : CertTree := (.branch false t206201 [(3,t206202),(5,t206203)])
theorem t181424_ok : checkTreeNode 11 72 12 [2,5,4,0,1,0,6,8,10,3] [] [] t181424 = true := by
  dsimp only [t181424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206201_ok,t206202_ok,t206203_ok]
  decide +kernel
def t147966 : CertTree := (.advance 1 3 t181431)
theorem t147966_ok : checkTreeNode 11 72 11 [2,7,4,0,1,0,6,10,5,3] [] [] t147966 = true := by
  dsimp only [t147966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181431_ok]
  decide +kernel
def t147965 : CertTree := (.conflictDup 1 3 4 6)
theorem t147965_ok : checkTreeNode 11 72 11 [2,7,4,0,1,10,6,0,5,3] [] [] t147965 = true := by
  decide +kernel
def t147964 : CertTree := (.conflictDup 1 3 3 5)
theorem t147964_ok : checkTreeNode 11 72 11 [2,7,4,10,1,0,6,0,5,3] [] [] t147964 = true := by
  decide +kernel
def t147963 : CertTree := (.dual 10001 [(476,p 0x2a520e3c731468a41852082902),(1429,p 0xa92838f1cc5162906)] [])
theorem t147963_ok : checkTreeNode 11 72 11 [2,7,4,0,1,0,6,0,5,3] [10] [] t147963 = true := by
  decide +kernel
def t147962 : CertTree := (.conflictDup 4 7 7 10)
theorem t147962_ok : checkTreeNode 11 72 11 [2,0,4,0,1,6,10,9,5,3] [] [] t147962 = true := by
  decide +kernel
def t147961 : CertTree := (.conflictDup 3 6 7 10)
theorem t147961_ok : checkTreeNode 11 72 11 [2,0,4,10,1,6,0,9,5,3] [] [] t147961 = true := by
  decide +kernel
def t147960 : CertTree := (.conflictDup 1 3 7 9)
theorem t147960_ok : checkTreeNode 11 72 11 [2,10,4,0,1,6,0,9,5,3] [] [] t147960 = true := by
  decide +kernel
def t147959 : CertTree := (.dual 10000 [(714,p 0x1528e614728f1c831a3082),(715,p 0xe1882)] [])
theorem t147959_ok : checkTreeNode 11 72 11 [2,0,4,0,1,6,0,9,5,3] [10] [] t147959 = true := by
  decide +kernel
def t147958 : CertTree := (.conflictDup 5 7 7 9)
theorem t147958_ok : checkTreeNode 11 72 11 [2,0,4,0,1,6,9,10,5,3] [] [] t147958 = true := by
  decide +kernel
def t147957 : CertTree := (.conflictDup 2 5 5 7)
theorem t147957_ok : checkTreeNode 11 72 11 [2,0,4,10,1,6,9,0,5,3] [] [] t147957 = true := by
  decide +kernel
def t147956 : CertTree := (.conflictDup 0 3 4 7)
theorem t147956_ok : checkTreeNode 11 72 11 [2,10,4,0,1,6,9,0,5,3] [] [] t147956 = true := by
  decide +kernel
def t147955 : CertTree := (.dual 10000 [(714,p 0x2a520e290614828f1c831a3082),(715,p 0x25080e1882)] [])
theorem t147955_ok : checkTreeNode 11 72 11 [2,0,4,0,1,6,9,0,5,3] [10] [] t147955 = true := by
  decide +kernel
def t147954 : CertTree := (.conflictDup 0 3 7 9)
theorem t147954_ok : checkTreeNode 11 72 11 [2,9,4,0,1,6,0,10,5,3] [] [] t147954 = true := by
  decide +kernel
def t147953 : CertTree := (.advance 0 2 t181430)
theorem t147953_ok : checkTreeNode 11 72 11 [2,9,4,0,1,6,10,0,5,3] [] [] t147953 = true := by
  dsimp only [t147953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181430_ok]
  decide +kernel
def t147952 : CertTree := (.conflictDup 0 2 3 5)
theorem t147952_ok : checkTreeNode 11 72 11 [2,9,4,10,1,6,0,0,5,3] [] [] t147952 = true := by
  decide +kernel
def t147951 : CertTree := (.dual 9998 [(714,p 0x2aa94730a39478e41862083102),(715,p 0x4a10)] [])
theorem t147951_ok : checkTreeNode 11 72 11 [2,9,4,0,1,6,0,0,5,3] [10] [] t147951 = true := by
  decide +kernel
def t147950 : CertTree := (.dual 10002 [(417,p 0xd1883122082),(1458,p 0xb14830e1882),(417,p 0x910830e1882)] [])
theorem t147950_ok : checkTreeNode 11 72 11 [2,0,4,0,1,7,10,5,6,3] [] [] t147950 = true := by
  decide +kernel
def t147949 : CertTree := (.conflictDup 2 4 7 10)
theorem t147949_ok : checkTreeNode 11 72 11 [2,0,4,10,1,7,0,5,6,3] [] [] t147949 = true := by
  decide +kernel
def t147948 : CertTree := (.conflictDup 1 3 7 10)
theorem t147948_ok : checkTreeNode 11 72 11 [2,10,4,0,1,7,0,5,6,3] [] [] t147948 = true := by
  decide +kernel
def t147947 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t147947_ok : checkTreeNode 11 72 11 [2,0,4,0,1,7,0,5,6,3] [10] [] t147947 = true := by
  decide +kernel
def t147946 : CertTree := (.dual 7 [(1,p 0xf18830e1882)] [])
theorem t147946_ok : checkTreeNode 11 72 11 [2,0,4,0,1,7,5,10,6,3] [] [] t147946 = true := by
  decide +kernel
def t147945 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t147945_ok : checkTreeNode 11 72 11 [2,0,4,10,1,7,5,0,6,3] [] [] t147945 = true := by
  decide +kernel
def t147944 : CertTree := (.conflictDup 0 2 5 7)
theorem t147944_ok : checkTreeNode 11 72 11 [2,10,4,0,1,7,5,0,6,3] [] [] t147944 = true := by
  decide +kernel
def t147943 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t147943_ok : checkTreeNode 11 72 11 [2,0,4,0,1,7,5,0,6,3] [10] [] t147943 = true := by
  decide +kernel
def t147942 : CertTree := (.branch false t181427 [(1,t181428),(3,t181429)])
theorem t147942_ok : checkTreeNode 11 72 11 [2,0,4,0,1,5,8,9,7,3] [] [] t147942 = true := by
  dsimp only [t147942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181427_ok,t181428_ok,t181429_ok]
  decide +kernel
def t147941 : CertTree := (.conflictDup 0 3 8 10)
theorem t147941_ok : checkTreeNode 11 72 11 [2,7,4,0,1,5,0,8,10,3] [] [] t147941 = true := by
  decide +kernel
def t147940 : CertTree := (.advance 1 3 t181426)
theorem t147940_ok : checkTreeNode 11 72 11 [2,7,4,0,1,5,10,8,0,3] [] [] t147940 = true := by
  dsimp only [t147940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181426_ok]
  decide +kernel
def t147939 : CertTree := (.conflictDup 1 3 3 5)
theorem t147939_ok : checkTreeNode 11 72 11 [2,7,4,10,1,5,0,8,0,3] [] [] t147939 = true := by
  decide +kernel
def t147938 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t147938_ok : checkTreeNode 11 72 11 [2,7,4,0,1,5,0,8,0,3] [10] [] t147938 = true := by
  decide +kernel
def t147937 : CertTree := (.advance 0 3 t181425)
theorem t147937_ok : checkTreeNode 11 72 11 [2,5,4,0,1,0,8,6,10,3] [] [] t147937 = true := by
  dsimp only [t147937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181425_ok]
  decide +kernel
def t147936 : CertTree := (.conflictDup 0 3 4 6)
theorem t147936_ok : checkTreeNode 11 72 11 [2,5,4,0,1,10,8,6,0,3] [] [] t147936 = true := by
  decide +kernel
def t147935 : CertTree := (.conflictDup 2 4 6 8)
theorem t147935_ok : checkTreeNode 11 72 11 [2,5,4,10,1,0,8,6,0,3] [] [] t147935 = true := by
  decide +kernel
def t147934 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t147934_ok : checkTreeNode 11 72 11 [2,5,4,0,1,0,8,6,0,3] [10] [] t147934 = true := by
  decide +kernel
def t147933 : CertTree := (.advance 0 3 t181424)
theorem t147933_ok : checkTreeNode 11 72 11 [2,5,4,0,1,0,6,8,10,3] [] [] t147933 = true := by
  dsimp only [t147933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181424_ok]
  decide +kernel
def t147932 : CertTree := (.conflictDup 0 3 4 6)
theorem t147932_ok : checkTreeNode 11 72 11 [2,5,4,0,1,10,6,8,0,3] [] [] t147932 = true := by
  decide +kernel
def t147931 : CertTree := (.conflictDup 2 4 6 8)
theorem t147931_ok : checkTreeNode 11 72 11 [2,5,4,10,1,0,6,8,0,3] [] [] t147931 = true := by
  decide +kernel
def t147930 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t147930_ok : checkTreeNode 11 72 11 [2,5,4,0,1,0,6,8,0,3] [10] [] t147930 = true := by
  decide +kernel
def t108667 : CertTree := (.branch false t147963 [(3,t147964),(5,t147965),(7,t147966)])
theorem t108667_ok : checkTreeNode 11 72 10 [2,7,4,0,1,0,6,0,5,3] [] [] t108667 = true := by
  dsimp only [t108667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147963_ok,t147964_ok,t147965_ok,t147966_ok]
  decide +kernel
def t108666 : CertTree := (.branch false t147959 [(1,t147960),(3,t147961),(6,t147962)])
theorem t108666_ok : checkTreeNode 11 72 10 [2,0,4,0,1,6,0,9,5,3] [] [] t108666 = true := by
  dsimp only [t108666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147959_ok,t147960_ok,t147961_ok,t147962_ok]
  decide +kernel
def t108665 : CertTree := (.branch false t147955 [(1,t147956),(3,t147957),(7,t147958)])
theorem t108665_ok : checkTreeNode 11 72 10 [2,0,4,0,1,6,9,0,5,3] [] [] t108665 = true := by
  dsimp only [t108665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147955_ok,t147956_ok,t147957_ok,t147958_ok]
  decide +kernel
def t108664 : CertTree := (.dual 10005 [(556,p 0x1554a39851ca1ce41a3082),(555,p 0xa9e39cc1ce50e1882),(556,p 0x54f1ce60e1882)] [])
theorem t108664_ok : checkTreeNode 11 72 10 [2,0,4,9,1,6,0,0,5,3] [] [] t108664 = true := by
  decide +kernel
def t108663 : CertTree := (.branch false t147951 [(3,t147952),(6,t147953),(7,t147954)])
theorem t108663_ok : checkTreeNode 11 72 10 [2,9,4,0,1,6,0,0,5,3] [] [] t108663 = true := by
  dsimp only [t108663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147951_ok,t147952_ok,t147953_ok,t147954_ok]
  decide +kernel
def t108662 : CertTree := (.dual 10000 [(714,p 0x55528e614728f1c831a3082),(715,p 0x25080e1882)] [])
theorem t108662_ok : checkTreeNode 11 72 10 [2,0,4,0,1,6,0,0,5,3] [9] [] t108662 = true := by
  decide +kernel
def t108661 : CertTree := (.branch false t147947 [(1,t147948),(3,t147949),(6,t147950)])
theorem t108661_ok : checkTreeNode 11 72 10 [2,0,4,0,1,7,0,5,6,3] [] [] t108661 = true := by
  dsimp only [t108661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147947_ok,t147948_ok,t147949_ok,t147950_ok]
  decide +kernel
def t108660 : CertTree := (.conflictDup 4 7 7 10)
theorem t108660_ok : checkTreeNode 11 72 10 [2,0,4,0,1,6,9,5,8,3] [] [] t108660 = true := by
  decide +kernel
def t108659 : CertTree := (.conflictDup 3 6 7 10)
theorem t108659_ok : checkTreeNode 11 72 10 [2,0,4,9,1,6,0,5,8,3] [] [] t108659 = true := by
  decide +kernel
def t108658 : CertTree := (.conflictDup 0 2 8 10)
theorem t108658_ok : checkTreeNode 11 72 10 [2,9,4,0,1,6,0,5,8,3] [] [] t108658 = true := by
  decide +kernel
def t108657 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t108657_ok : checkTreeNode 11 72 10 [2,0,4,0,1,6,0,5,8,3] [9] [] t108657 = true := by
  decide +kernel
def t108656 : CertTree := (.conflictDup 1 3 8 10)
theorem t108656_ok : checkTreeNode 11 72 10 [2,8,4,0,1,6,0,5,9,3] [] [] t108656 = true := by
  decide +kernel
def t108655 : CertTree := (.conflictDup 0 3 6 8)
theorem t108655_ok : checkTreeNode 11 72 10 [2,8,4,0,1,6,9,5,0,3] [] [] t108655 = true := by
  decide +kernel
def t108654 : CertTree := (.conflictDup 0 2 3 5)
theorem t108654_ok : checkTreeNode 11 72 10 [2,8,4,9,1,6,0,5,0,3] [] [] t108654 = true := by
  decide +kernel
def t108653 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t108653_ok : checkTreeNode 11 72 10 [2,8,4,0,1,6,0,5,0,3] [9] [] t108653 = true := by
  decide +kernel
def t108652 : CertTree := (.branch false t147943 [(1,t147944),(3,t147945),(7,t147946)])
theorem t108652_ok : checkTreeNode 11 72 10 [2,0,4,0,1,7,5,0,6,3] [] [] t108652 = true := by
  dsimp only [t108652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147943_ok,t147944_ok,t147945_ok,t147946_ok]
  decide +kernel
def t108651 : CertTree := (.conflictDup 4 7 7 9)
theorem t108651_ok : checkTreeNode 11 72 10 [2,0,4,0,1,5,9,8,7,3] [] [] t108651 = true := by
  decide +kernel
def t108650 : CertTree := (.conflictDup 3 5 8 10)
theorem t108650_ok : checkTreeNode 11 72 10 [2,0,4,9,1,5,0,8,7,3] [] [] t108650 = true := by
  decide +kernel
def t108649 : CertTree := (.conflictDup 0 3 7 9)
theorem t108649_ok : checkTreeNode 11 72 10 [2,9,4,0,1,5,0,8,7,3] [] [] t108649 = true := by
  decide +kernel
def t108648 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t108648_ok : checkTreeNode 11 72 10 [2,0,4,0,1,5,0,8,7,3] [9] [] t108648 = true := by
  decide +kernel
def t108647 : CertTree := (.advance 8 10 t147942)
theorem t108647_ok : checkTreeNode 11 72 10 [2,0,4,0,1,5,8,9,7,3] [] [] t108647 = true := by
  dsimp only [t108647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147942_ok]
  decide +kernel
def t108646 : CertTree := (.conflictDup 3 5 8 10)
theorem t108646_ok : checkTreeNode 11 72 10 [2,0,4,9,1,5,8,0,7,3] [] [] t108646 = true := by
  decide +kernel
def t108645 : CertTree := (.conflictDup 1 3 5 7)
theorem t108645_ok : checkTreeNode 11 72 10 [2,9,4,0,1,5,8,0,7,3] [] [] t108645 = true := by
  decide +kernel
def t108644 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t108644_ok : checkTreeNode 11 72 10 [2,0,4,0,1,5,8,0,7,3] [9] [] t108644 = true := by
  decide +kernel
def t108643 : CertTree := (.conflictDup 4 7 7 9)
theorem t108643_ok : checkTreeNode 11 72 10 [2,0,4,0,1,5,9,7,8,3] [] [] t108643 = true := by
  decide +kernel
def t108642 : CertTree := (.conflictDup 3 6 7 9)
theorem t108642_ok : checkTreeNode 11 72 10 [2,0,4,9,1,5,0,7,8,3] [] [] t108642 = true := by
  decide +kernel
def t108641 : CertTree := (.conflictDup 0 2 8 10)
theorem t108641_ok : checkTreeNode 11 72 10 [2,9,4,0,1,5,0,7,8,3] [] [] t108641 = true := by
  decide +kernel
def t108640 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t108640_ok : checkTreeNode 11 72 10 [2,0,4,0,1,5,0,7,8,3] [9] [] t108640 = true := by
  decide +kernel
def t108639 : CertTree := (.dual 10003 [(1429,p 0xf18830e1882),(1071,p 0xe1882)] [])
theorem t108639_ok : checkTreeNode 11 72 10 [2,0,4,0,1,5,8,7,9,3] [] [] t108639 = true := by
  decide +kernel
def t108638 : CertTree := (.conflictDup 3 6 6 8)
theorem t108638_ok : checkTreeNode 11 72 10 [2,0,4,9,1,5,8,7,0,3] [] [] t108638 = true := by
  decide +kernel
def t108637 : CertTree := (.conflictDup 0 3 6 8)
theorem t108637_ok : checkTreeNode 11 72 10 [2,9,4,0,1,5,8,7,0,3] [] [] t108637 = true := by
  decide +kernel
def t108636 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t108636_ok : checkTreeNode 11 72 10 [2,0,4,0,1,5,8,7,0,3] [9] [] t108636 = true := by
  decide +kernel
def t108635 : CertTree := (.conflictDup 1 3 8 10)
theorem t108635_ok : checkTreeNode 11 72 10 [2,8,4,0,1,5,0,7,9,3] [] [] t108635 = true := by
  decide +kernel
def t108634 : CertTree := (.conflictDup 0 3 5 7)
theorem t108634_ok : checkTreeNode 11 72 10 [2,8,4,0,1,5,9,7,0,3] [] [] t108634 = true := by
  decide +kernel
def t108633 : CertTree := (.conflictDup 0 2 3 5)
theorem t108633_ok : checkTreeNode 11 72 10 [2,8,4,9,1,5,0,7,0,3] [] [] t108633 = true := by
  decide +kernel
def t108632 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t108632_ok : checkTreeNode 11 72 10 [2,8,4,0,1,5,0,7,0,3] [9] [] t108632 = true := by
  decide +kernel
def t108631 : CertTree := (.dual 10003 [(1429,p 0xf18830e1882),(1071,p 0xe1882)] [])
theorem t108631_ok : checkTreeNode 11 72 10 [2,0,4,0,1,5,7,9,8,3] [] [] t108631 = true := by
  decide +kernel
def t108630 : CertTree := (.conflictDup 2 4 4 7)
theorem t108630_ok : checkTreeNode 11 72 10 [2,0,4,9,1,5,7,0,8,3] [] [] t108630 = true := by
  decide +kernel
def t108629 : CertTree := (.conflictDup 0 2 8 10)
theorem t108629_ok : checkTreeNode 11 72 10 [2,9,4,0,1,5,7,0,8,3] [] [] t108629 = true := by
  decide +kernel
def t108628 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t108628_ok : checkTreeNode 11 72 10 [2,0,4,0,1,5,7,0,8,3] [9] [] t108628 = true := by
  decide +kernel
def t108627 : CertTree := (.branch false t147938 [(3,t147939),(6,t147940),(8,t147941)])
theorem t108627_ok : checkTreeNode 11 72 10 [2,7,4,0,1,5,0,8,0,3] [] [] t108627 = true := by
  dsimp only [t108627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147938_ok,t147939_ok,t147940_ok,t147941_ok]
  decide +kernel
def t108626 : CertTree := (.branch false t147934 [(3,t147935),(5,t147936),(8,t147937)])
theorem t108626_ok : checkTreeNode 11 72 10 [2,5,4,0,1,0,8,6,0,3] [] [] t108626 = true := by
  dsimp only [t108626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147934_ok,t147935_ok,t147936_ok,t147937_ok]
  decide +kernel
def t108625 : CertTree := (.branch false t147930 [(3,t147931),(5,t147932),(8,t147933)])
theorem t108625_ok : checkTreeNode 11 72 10 [2,5,4,0,1,0,6,8,0,3] [] [] t108625 = true := by
  dsimp only [t108625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147930_ok,t147931_ok,t147932_ok,t147933_ok]
  decide +kernel
def t69158 : CertTree := (.advance 0 2 t108667)
theorem t69158_ok : checkTreeNode 11 72 9 [2,7,4,0,1,0,6,0,5,3] [] [] t69158 = true := by
  dsimp only [t69158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108667_ok]
  decide +kernel
def t69157 : CertTree := (.branch false t108662 [(1,t108663),(3,t108664),(6,t108665),(7,t108666)])
theorem t69157_ok : checkTreeNode 11 72 9 [2,0,4,0,1,6,0,0,5,3] [] [] t69157 = true := by
  dsimp only [t69157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108662_ok,t108663_ok,t108664_ok,t108665_ok,t108666_ok]
  decide +kernel
def t69156 : CertTree := (.advance 8 10 t108661)
theorem t69156_ok : checkTreeNode 11 72 9 [2,0,4,0,1,7,0,5,6,3] [] [] t69156 = true := by
  dsimp only [t69156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108661_ok]
  decide +kernel
def t69155 : CertTree := (.branch false t108657 [(1,t108658),(3,t108659),(6,t108660)])
theorem t69155_ok : checkTreeNode 11 72 9 [2,0,4,0,1,6,0,5,8,3] [] [] t69155 = true := by
  dsimp only [t69155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108657_ok,t108658_ok,t108659_ok,t108660_ok]
  decide +kernel
def t69154 : CertTree := (.dual 80 [(2,p 0x54a4a0524e29261492911c831a3082),(10,p 0x15292812938d14830e1882),(5,p 0x29290e1882)] [])
theorem t69154_ok : checkTreeNode 11 72 9 [2,0,4,0,1,6,8,5,0,3] [] [] t69154 = true := by
  decide +kernel
def t69153 : CertTree := (.dual 9998 [(833,p 0x2a525054839841ca20e4162882),(417,p 0xa94940f1ce60e1882),(833,p 0x2a52501ce70a1082)] [])
theorem t69153_ok : checkTreeNode 11 72 9 [2,0,4,8,1,6,0,5,0,3] [] [] t69153 = true := by
  decide +kernel
def t69152 : CertTree := (.branch false t108653 [(3,t108654),(6,t108655),(8,t108656)])
theorem t69152_ok : checkTreeNode 11 72 9 [2,8,4,0,1,6,0,5,0,3] [] [] t69152 = true := by
  dsimp only [t69152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108653_ok,t108654_ok,t108655_ok,t108656_ok]
  decide +kernel
def t69151 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t69151_ok : checkTreeNode 11 72 9 [2,0,4,0,1,6,0,5,0,3] [8] [] t69151 = true := by
  decide +kernel
def t69150 : CertTree := (.advance 8 10 t108652)
theorem t69150_ok : checkTreeNode 11 72 9 [2,0,4,0,1,7,5,0,6,3] [] [] t69150 = true := by
  dsimp only [t69150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108652_ok]
  decide +kernel
def t69149 : CertTree := (.conflictDup 5 7 8 10)
theorem t69149_ok : checkTreeNode 11 72 9 [2,0,4,0,1,6,5,0,8,3] [] [] t69149 = true := by
  decide +kernel
def t69148 : CertTree := (.dual 80 [(2,p 0x54a4a0524e29261492911c831a3082),(10,p 0x15292812938d14830e1882),(5,p 0x29290e1882)] [])
theorem t69148_ok : checkTreeNode 11 72 9 [2,0,4,0,1,6,5,8,0,3] [] [] t69148 = true := by
  decide +kernel
def t69147 : CertTree := (.conflictDup 2 4 4 7)
theorem t69147_ok : checkTreeNode 11 72 9 [2,0,4,8,1,6,5,0,0,3] [] [] t69147 = true := by
  decide +kernel
def t69146 : CertTree := (.conflictDup 1 3 4 7)
theorem t69146_ok : checkTreeNode 11 72 9 [2,8,4,0,1,6,5,0,0,3] [] [] t69146 = true := by
  decide +kernel
def t69145 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t69145_ok : checkTreeNode 11 72 9 [2,0,4,0,1,6,5,0,0,3] [8] [] t69145 = true := by
  decide +kernel
def t69144 : CertTree := (.branch false t108648 [(1,t108649),(3,t108650),(6,t108651)])
theorem t69144_ok : checkTreeNode 11 72 9 [2,0,4,0,1,5,0,8,7,3] [] [] t69144 = true := by
  dsimp only [t69144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108648_ok,t108649_ok,t108650_ok,t108651_ok]
  decide +kernel
def t69143 : CertTree := (.branch false t108644 [(1,t108645),(3,t108646),(7,t108647)])
theorem t69143_ok : checkTreeNode 11 72 9 [2,0,4,0,1,5,8,0,7,3] [] [] t69143 = true := by
  dsimp only [t69143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108644_ok,t108645_ok,t108646_ok,t108647_ok]
  decide +kernel
def t69142 : CertTree := (.dual 5 [(1,p 0xaa639cc1ce5121882)] [])
theorem t69142_ok : checkTreeNode 11 72 9 [2,0,4,8,1,5,0,0,7,3] [] [] t69142 = true := by
  decide +kernel
def t69141 : CertTree := (.conflictDup 0 2 8 10)
theorem t69141_ok : checkTreeNode 11 72 9 [2,8,4,0,1,5,0,0,7,3] [] [] t69141 = true := by
  decide +kernel
def t69140 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t69140_ok : checkTreeNode 11 72 9 [2,0,4,0,1,5,0,0,7,3] [8] [] t69140 = true := by
  decide +kernel
def t69139 : CertTree := (.branch false t108640 [(1,t108641),(3,t108642),(6,t108643)])
theorem t69139_ok : checkTreeNode 11 72 9 [2,0,4,0,1,5,0,7,8,3] [] [] t69139 = true := by
  dsimp only [t69139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108640_ok,t108641_ok,t108642_ok,t108643_ok]
  decide +kernel
def t69138 : CertTree := (.branch false t108636 [(1,t108637),(3,t108638),(8,t108639)])
theorem t69138_ok : checkTreeNode 11 72 9 [2,0,4,0,1,5,8,7,0,3] [] [] t69138 = true := by
  dsimp only [t69138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108636_ok,t108637_ok,t108638_ok,t108639_ok]
  decide +kernel
def t69137 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t69137_ok : checkTreeNode 11 72 9 [2,0,4,8,1,5,0,7,0,3] [] [] t69137 = true := by
  decide +kernel
def t69136 : CertTree := (.branch false t108632 [(3,t108633),(6,t108634),(8,t108635)])
theorem t69136_ok : checkTreeNode 11 72 9 [2,8,4,0,1,5,0,7,0,3] [] [] t69136 = true := by
  dsimp only [t69136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108632_ok,t108633_ok,t108634_ok,t108635_ok]
  decide +kernel
def t69135 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t69135_ok : checkTreeNode 11 72 9 [2,0,4,0,1,5,0,7,0,3] [8] [] t69135 = true := by
  decide +kernel
def t69134 : CertTree := (.branch false t108628 [(1,t108629),(3,t108630),(7,t108631)])
theorem t69134_ok : checkTreeNode 11 72 9 [2,0,4,0,1,5,7,0,8,3] [] [] t69134 = true := by
  dsimp only [t69134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108628_ok,t108629_ok,t108630_ok,t108631_ok]
  decide +kernel
def t69133 : CertTree := (.dual 80 [(2,p 0x54a4a0524e29261492911c831a3082),(10,p 0x15292812938d14830e1882),(5,p 0x29290e1882)] [])
theorem t69133_ok : checkTreeNode 11 72 9 [2,0,4,0,1,5,7,8,0,3] [] [] t69133 = true := by
  decide +kernel
def t69132 : CertTree := (.conflictDup 2 4 5 7)
theorem t69132_ok : checkTreeNode 11 72 9 [2,0,4,8,1,5,7,0,0,3] [] [] t69132 = true := by
  decide +kernel
def t69131 : CertTree := (.conflictDup 1 3 5 7)
theorem t69131_ok : checkTreeNode 11 72 9 [2,8,4,0,1,5,7,0,0,3] [] [] t69131 = true := by
  decide +kernel
def t69130 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t69130_ok : checkTreeNode 11 72 9 [2,0,4,0,1,5,7,0,0,3] [8] [] t69130 = true := by
  decide +kernel
def t69129 : CertTree := (.conflictDup 1 3 8 10)
theorem t69129_ok : checkTreeNode 11 72 9 [2,7,4,0,1,5,0,0,8,3] [] [] t69129 = true := by
  decide +kernel
def t69128 : CertTree := (.advance 0 2 t108627)
theorem t69128_ok : checkTreeNode 11 72 9 [2,7,4,0,1,5,0,8,0,3] [] [] t69128 = true := by
  dsimp only [t69128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108627_ok]
  decide +kernel
def t69127 : CertTree := (.conflictDup 0 3 5 7)
theorem t69127_ok : checkTreeNode 11 72 9 [2,7,4,0,1,5,8,0,0,3] [] [] t69127 = true := by
  decide +kernel
def t69126 : CertTree := (.conflictDup 0 2 3 5)
theorem t69126_ok : checkTreeNode 11 72 9 [2,7,4,8,1,5,0,0,0,3] [] [] t69126 = true := by
  decide +kernel
def t69125 : CertTree := (.dual 30 [(1,p 0xaaaa94730839478c41852082902),(2,p 0xaaaa90730739468a41842082102),(2,p 0x5553c73982908),(1,p 0x14948739c2108)] [])
theorem t69125_ok : checkTreeNode 11 72 9 [2,7,4,0,1,5,0,0,0,3] [8] [] t69125 = true := by
  decide +kernel
def t69124 : CertTree := (.conflictDup 0 3 8 10)
theorem t69124_ok : checkTreeNode 11 72 9 [2,5,4,0,1,0,0,6,8,3] [] [] t69124 = true := by
  decide +kernel
def t69123 : CertTree := (.advance 1 3 t108626)
theorem t69123_ok : checkTreeNode 11 72 9 [2,5,4,0,1,0,8,6,0,3] [] [] t69123 = true := by
  dsimp only [t69123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108626_ok]
  decide +kernel
def t69122 : CertTree := (.conflictDup 1 3 4 6)
theorem t69122_ok : checkTreeNode 11 72 9 [2,5,4,0,1,8,0,6,0,3] [] [] t69122 = true := by
  decide +kernel
def t69121 : CertTree := (.conflictDup 1 3 3 5)
theorem t69121_ok : checkTreeNode 11 72 9 [2,5,4,8,1,0,0,6,0,3] [] [] t69121 = true := by
  decide +kernel
def t69120 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t69120_ok : checkTreeNode 11 72 9 [2,5,4,0,1,0,0,6,0,3] [8] [] t69120 = true := by
  decide +kernel
def t69119 : CertTree := (.conflictDup 0 3 8 10)
theorem t69119_ok : checkTreeNode 11 72 9 [2,5,4,0,1,0,6,0,8,3] [] [] t69119 = true := by
  decide +kernel
def t69118 : CertTree := (.advance 1 3 t108625)
theorem t69118_ok : checkTreeNode 11 72 9 [2,5,4,0,1,0,6,8,0,3] [] [] t69118 = true := by
  dsimp only [t69118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t108625_ok]
  decide +kernel
def t69117 : CertTree := (.conflictDup 1 3 4 6)
theorem t69117_ok : checkTreeNode 11 72 9 [2,5,4,0,1,8,6,0,0,3] [] [] t69117 = true := by
  decide +kernel
def t69116 : CertTree := (.conflictDup 1 3 3 5)
theorem t69116_ok : checkTreeNode 11 72 9 [2,5,4,8,1,0,6,0,0,3] [] [] t69116 = true := by
  decide +kernel
def t69115 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t69115_ok : checkTreeNode 11 72 9 [2,5,4,0,1,0,6,0,0,3] [8] [] t69115 = true := by
  decide +kernel
def t37450 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t37450_ok : checkTreeNode 11 72 8 [2,0,4,0,1,0,7,6,5,3] [] [] t37450 = true := by
  decide +kernel
def t37449 : CertTree := (.conflictDup 4 6 8 10)
theorem t37449_ok : checkTreeNode 11 72 8 [2,0,4,0,1,7,0,6,5,3] [] [] t37449 = true := by
  decide +kernel
def t37448 : CertTree := (.conflictDup 3 5 8 10)
theorem t37448_ok : checkTreeNode 11 72 8 [2,0,4,7,1,0,0,6,5,3] [] [] t37448 = true := by
  decide +kernel
def t37447 : CertTree := (.conflictDup 1 3 7 9)
theorem t37447_ok : checkTreeNode 11 72 8 [2,7,4,0,1,0,0,6,5,3] [] [] t37447 = true := by
  decide +kernel
def t37446 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t37446_ok : checkTreeNode 11 72 8 [2,0,4,0,1,0,0,6,5,3] [7] [] t37446 = true := by
  decide +kernel
def t37445 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t37445_ok : checkTreeNode 11 72 8 [2,0,4,0,1,0,6,7,5,3] [] [] t37445 = true := by
  decide +kernel
def t37444 : CertTree := (.conflictDup 4 6 8 10)
theorem t37444_ok : checkTreeNode 11 72 8 [2,0,4,0,1,7,6,0,5,3] [] [] t37444 = true := by
  decide +kernel
def t37443 : CertTree := (.conflictDup 3 5 8 10)
theorem t37443_ok : checkTreeNode 11 72 8 [2,0,4,7,1,0,6,0,5,3] [] [] t37443 = true := by
  decide +kernel
def t37442 : CertTree := (.advance 8 10 t69158)
theorem t37442_ok : checkTreeNode 11 72 8 [2,7,4,0,1,0,6,0,5,3] [] [] t37442 = true := by
  dsimp only [t37442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69158_ok]
  decide +kernel
def t37441 : CertTree := (.dual 20 [(1,p 0x54a41ca90628f1883162882),(1,p 0x54a41c88e628d1483122082),(1,p 0x29081e318a14840e1882)] [])
theorem t37441_ok : checkTreeNode 11 72 8 [2,0,4,0,1,0,6,0,5,3] [7] [] t37441 = true := by
  decide +kernel
def t37440 : CertTree := (.advance 8 10 t69157)
theorem t37440_ok : checkTreeNode 11 72 8 [2,0,4,0,1,6,0,0,5,3] [] [] t37440 = true := by
  dsimp only [t37440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69157_ok]
  decide +kernel
def t37439 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t37439_ok : checkTreeNode 11 72 8 [2,0,4,0,1,0,7,5,6,3] [] [] t37439 = true := by
  decide +kernel
def t37438 : CertTree := (.advance 4 6 t69156)
theorem t37438_ok : checkTreeNode 11 72 8 [2,0,4,0,1,7,0,5,6,3] [] [] t37438 = true := by
  dsimp only [t37438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69156_ok]
  decide +kernel
def t37437 : CertTree := (.conflictDup 2 4 7 9)
theorem t37437_ok : checkTreeNode 11 72 8 [2,0,4,7,1,0,0,5,6,3] [] [] t37437 = true := by
  decide +kernel
def t37436 : CertTree := (.conflictDup 0 2 8 10)
theorem t37436_ok : checkTreeNode 11 72 8 [2,7,4,0,1,0,0,5,6,3] [] [] t37436 = true := by
  decide +kernel
def t37435 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t37435_ok : checkTreeNode 11 72 8 [2,0,4,0,1,0,0,5,6,3] [7] [] t37435 = true := by
  decide +kernel
def t37434 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t37434_ok : checkTreeNode 11 72 8 [2,0,4,0,1,0,6,5,7,3] [] [] t37434 = true := by
  decide +kernel
def t37433 : CertTree := (.dual 40 [(2,p 0x54a4a0524e292614929120831a2882),(5,p 0x2a525014840e1882)] [])
theorem t37433_ok : checkTreeNode 11 72 8 [2,0,4,0,1,7,6,5,0,3] [] [] t37433 = true := by
  decide +kernel
def t37432 : CertTree := (.conflictDup 2 4 6 8)
theorem t37432_ok : checkTreeNode 11 72 8 [2,0,4,7,1,0,6,5,0,3] [] [] t37432 = true := by
  decide +kernel
def t37431 : CertTree := (.conflictDup 1 3 6 8)
theorem t37431_ok : checkTreeNode 11 72 8 [2,7,4,0,1,0,6,5,0,3] [] [] t37431 = true := by
  decide +kernel
def t37430 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t37430_ok : checkTreeNode 11 72 8 [2,0,4,0,1,0,6,5,0,3] [7] [] t37430 = true := by
  decide +kernel
def t37429 : CertTree := (.branch false t69151 [(1,t69152),(3,t69153),(6,t69154),(8,t69155)])
theorem t37429_ok : checkTreeNode 11 72 8 [2,0,4,0,1,6,0,5,0,3] [] [] t37429 = true := by
  dsimp only [t37429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69151_ok,t69152_ok,t69153_ok,t69154_ok,t69155_ok]
  decide +kernel
def t37428 : CertTree := (.conflictDup 1 3 8 10)
theorem t37428_ok : checkTreeNode 11 72 8 [2,6,4,0,1,0,0,5,7,3] [] [] t37428 = true := by
  decide +kernel
def t37427 : CertTree := (.conflictDup 0 3 6 8)
theorem t37427_ok : checkTreeNode 11 72 8 [2,6,4,0,1,0,7,5,0,3] [] [] t37427 = true := by
  decide +kernel
def t37426 : CertTree := (.conflictDup 0 2 4 6)
theorem t37426_ok : checkTreeNode 11 72 8 [2,6,4,0,1,7,0,5,0,3] [] [] t37426 = true := by
  decide +kernel
def t37425 : CertTree := (.conflictDup 0 2 3 5)
theorem t37425_ok : checkTreeNode 11 72 8 [2,6,4,7,1,0,0,5,0,3] [] [] t37425 = true := by
  decide +kernel
def t37424 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t37424_ok : checkTreeNode 11 72 8 [2,6,4,0,1,0,0,5,0,3] [7] [] t37424 = true := by
  decide +kernel
def t37423 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t37423_ok : checkTreeNode 11 72 8 [2,0,4,0,1,0,5,7,6,3] [] [] t37423 = true := by
  decide +kernel
def t37422 : CertTree := (.advance 4 6 t69150)
theorem t37422_ok : checkTreeNode 11 72 8 [2,0,4,0,1,7,5,0,6,3] [] [] t37422 = true := by
  dsimp only [t37422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69150_ok]
  decide +kernel
def t37421 : CertTree := (.dual 10000 [(833,p 0x2a520e448314398818c3162882),(417,p 0x1529071e398a1cc4162882),(833,p 0x4210)] [])
theorem t37421_ok : checkTreeNode 11 72 8 [2,0,4,7,1,0,5,0,6,3] [] [] t37421 = true := by
  decide +kernel
def t37420 : CertTree := (.conflictDup 0 2 8 10)
theorem t37420_ok : checkTreeNode 11 72 8 [2,7,4,0,1,0,5,0,6,3] [] [] t37420 = true := by
  decide +kernel
def t37419 : CertTree := (.dual 20 [(1,p 0x54a41ca90628f1883162882),(1,p 0x54a41c88e628d1483122082),(1,p 0x29081e318a14840e1882)] [])
theorem t37419_ok : checkTreeNode 11 72 8 [2,0,4,0,1,0,5,0,6,3] [7] [] t37419 = true := by
  decide +kernel
def t37418 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t37418_ok : checkTreeNode 11 72 8 [2,0,4,0,1,0,5,6,7,3] [] [] t37418 = true := by
  decide +kernel
def t37417 : CertTree := (.dual 40 [(2,p 0x54a4a0524e292614929120831a2882),(5,p 0x2a525014840e1882)] [])
theorem t37417_ok : checkTreeNode 11 72 8 [2,0,4,0,1,7,5,6,0,3] [] [] t37417 = true := by
  decide +kernel
def t37416 : CertTree := (.conflictDup 2 4 6 8)
theorem t37416_ok : checkTreeNode 11 72 8 [2,0,4,7,1,0,5,6,0,3] [] [] t37416 = true := by
  decide +kernel
def t37415 : CertTree := (.conflictDup 1 3 6 8)
theorem t37415_ok : checkTreeNode 11 72 8 [2,7,4,0,1,0,5,6,0,3] [] [] t37415 = true := by
  decide +kernel
def t37414 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t37414_ok : checkTreeNode 11 72 8 [2,0,4,0,1,0,5,6,0,3] [7] [] t37414 = true := by
  decide +kernel
def t37413 : CertTree := (.branch false t69145 [(1,t69146),(3,t69147),(7,t69148),(8,t69149)])
theorem t37413_ok : checkTreeNode 11 72 8 [2,0,4,0,1,6,5,0,0,3] [] [] t37413 = true := by
  dsimp only [t37413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69145_ok,t69146_ok,t69147_ok,t69148_ok,t69149_ok]
  decide +kernel
def t37412 : CertTree := (.conflictDup 1 3 8 10)
theorem t37412_ok : checkTreeNode 11 72 8 [2,6,4,0,1,0,5,0,7,3] [] [] t37412 = true := by
  decide +kernel
def t37411 : CertTree := (.conflictDup 0 3 6 8)
theorem t37411_ok : checkTreeNode 11 72 8 [2,6,4,0,1,0,5,7,0,3] [] [] t37411 = true := by
  decide +kernel
def t37410 : CertTree := (.conflictDup 0 3 5 7)
theorem t37410_ok : checkTreeNode 11 72 8 [2,6,4,0,1,7,5,0,0,3] [] [] t37410 = true := by
  decide +kernel
def t37409 : CertTree := (.conflictDup 0 2 3 5)
theorem t37409_ok : checkTreeNode 11 72 8 [2,6,4,7,1,0,5,0,0,3] [] [] t37409 = true := by
  decide +kernel
def t37408 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t37408_ok : checkTreeNode 11 72 8 [2,6,4,0,1,0,5,0,0,3] [7] [] t37408 = true := by
  decide +kernel
def t37407 : CertTree := (.branch false t69140 [(1,t69141),(3,t69142),(6,t69143),(7,t69144)])
theorem t37407_ok : checkTreeNode 11 72 8 [2,0,4,0,1,5,0,0,7,3] [] [] t37407 = true := by
  dsimp only [t37407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69140_ok,t69141_ok,t69142_ok,t69143_ok,t69144_ok]
  decide +kernel
def t37406 : CertTree := (.branch false t69135 [(1,t69136),(3,t69137),(6,t69138),(8,t69139)])
theorem t37406_ok : checkTreeNode 11 72 8 [2,0,4,0,1,5,0,7,0,3] [] [] t37406 = true := by
  dsimp only [t37406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69135_ok,t69136_ok,t69137_ok,t69138_ok,t69139_ok]
  decide +kernel
def t37405 : CertTree := (.branch false t69130 [(1,t69131),(3,t69132),(7,t69133),(8,t69134)])
theorem t37405_ok : checkTreeNode 11 72 8 [2,0,4,0,1,5,7,0,0,3] [] [] t37405 = true := by
  dsimp only [t37405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69130_ok,t69131_ok,t69132_ok,t69133_ok,t69134_ok]
  decide +kernel
def t37404 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t37404_ok : checkTreeNode 11 72 8 [2,0,4,7,1,5,0,0,0,3] [] [] t37404 = true := by
  decide +kernel
def t37403 : CertTree := (.branch false t69125 [(3,t69126),(6,t69127),(7,t69128),(8,t69129)])
theorem t37403_ok : checkTreeNode 11 72 8 [2,7,4,0,1,5,0,0,0,3] [] [] t37403 = true := by
  dsimp only [t37403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69125_ok,t69126_ok,t69127_ok,t69128_ok,t69129_ok]
  decide +kernel
def t37402 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t37402_ok : checkTreeNode 11 72 8 [2,0,4,0,1,5,0,0,0,3] [7] [] t37402 = true := by
  decide +kernel
def t37401 : CertTree := (.branch false t69120 [(3,t69121),(5,t69122),(6,t69123),(8,t69124)])
theorem t37401_ok : checkTreeNode 11 72 8 [2,5,4,0,1,0,0,6,0,3] [] [] t37401 = true := by
  dsimp only [t37401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69120_ok,t69121_ok,t69122_ok,t69123_ok,t69124_ok]
  decide +kernel
def t37400 : CertTree := (.branch false t69115 [(3,t69116),(5,t69117),(7,t69118),(8,t69119)])
theorem t37400_ok : checkTreeNode 11 72 8 [2,5,4,0,1,0,6,0,0,3] [] [] t37400 = true := by
  dsimp only [t37400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69115_ok,t69116_ok,t69117_ok,t69118_ok,t69119_ok]
  decide +kernel
def t17555 : CertTree := (.branch false t37446 [(1,t37447),(3,t37448),(5,t37449),(6,t37450)])
theorem t17555_ok : checkTreeNode 11 72 7 [2,0,4,0,1,0,0,6,5,3] [] [] t17555 = true := by
  dsimp only [t17555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37446_ok,t37447_ok,t37448_ok,t37449_ok,t37450_ok]
  decide +kernel
def t17554 : CertTree := (.branch false t37441 [(1,t37442),(3,t37443),(5,t37444),(7,t37445)])
theorem t17554_ok : checkTreeNode 11 72 7 [2,0,4,0,1,0,6,0,5,3] [] [] t17554 = true := by
  dsimp only [t17554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37441_ok,t37442_ok,t37443_ok,t37444_ok,t37445_ok]
  decide +kernel
def t17553 : CertTree := (.advance 4 6 t37440)
theorem t17553_ok : checkTreeNode 11 72 7 [2,0,4,0,1,6,0,0,5,3] [] [] t17553 = true := by
  dsimp only [t17553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37440_ok]
  decide +kernel
def t17552 : CertTree := (.dual 8 [(1,p 0x5553c7314398818c3162882),(1,p 0x99e318c)] [])
theorem t17552_ok : checkTreeNode 11 72 7 [2,0,4,6,1,0,0,0,5,3] [] [] t17552 = true := by
  decide +kernel
def t17551 : CertTree := (.conflictDup 0 2 8 10)
theorem t17551_ok : checkTreeNode 11 72 7 [2,6,4,0,1,0,0,0,5,3] [] [] t17551 = true := by
  decide +kernel
def t17550 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t17550_ok : checkTreeNode 11 72 7 [2,0,4,0,1,0,0,0,5,3] [6] [] t17550 = true := by
  decide +kernel
def t17549 : CertTree := (.branch false t37435 [(1,t37436),(3,t37437),(5,t37438),(6,t37439)])
theorem t17549_ok : checkTreeNode 11 72 7 [2,0,4,0,1,0,0,5,6,3] [] [] t17549 = true := by
  dsimp only [t17549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37435_ok,t37436_ok,t37437_ok,t37438_ok,t37439_ok]
  decide +kernel
def t17548 : CertTree := (.branch false t37430 [(1,t37431),(3,t37432),(5,t37433),(8,t37434)])
theorem t17548_ok : checkTreeNode 11 72 7 [2,0,4,0,1,0,6,5,0,3] [] [] t17548 = true := by
  dsimp only [t17548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37430_ok,t37431_ok,t37432_ok,t37433_ok,t37434_ok]
  decide +kernel
def t17547 : CertTree := (.advance 4 6 t37429)
theorem t17547_ok : checkTreeNode 11 72 7 [2,0,4,0,1,6,0,5,0,3] [] [] t17547 = true := by
  dsimp only [t17547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37429_ok]
  decide +kernel
def t17546 : CertTree := (.dual 10002 [(313,p 0xa949415548314398818c3162882),(937,p 0xa949415447314318818c3162882),(1875,p 0x4a52)] [])
theorem t17546_ok : checkTreeNode 11 72 7 [2,0,4,6,1,0,0,5,0,3] [] [] t17546 = true := by
  decide +kernel
def t17545 : CertTree := (.branch false t37424 [(3,t37425),(5,t37426),(6,t37427),(8,t37428)])
theorem t17545_ok : checkTreeNode 11 72 7 [2,6,4,0,1,0,0,5,0,3] [] [] t17545 = true := by
  dsimp only [t17545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37424_ok,t37425_ok,t37426_ok,t37427_ok,t37428_ok]
  decide +kernel
def t17544 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t17544_ok : checkTreeNode 11 72 7 [2,0,4,0,1,0,0,5,0,3] [6] [] t17544 = true := by
  decide +kernel
def t17543 : CertTree := (.branch false t37419 [(1,t37420),(3,t37421),(5,t37422),(7,t37423)])
theorem t17543_ok : checkTreeNode 11 72 7 [2,0,4,0,1,0,5,0,6,3] [] [] t17543 = true := by
  dsimp only [t17543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37419_ok,t37420_ok,t37421_ok,t37422_ok,t37423_ok]
  decide +kernel
def t17542 : CertTree := (.branch false t37414 [(1,t37415),(3,t37416),(5,t37417),(8,t37418)])
theorem t17542_ok : checkTreeNode 11 72 7 [2,0,4,0,1,0,5,6,0,3] [] [] t17542 = true := by
  dsimp only [t17542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37414_ok,t37415_ok,t37416_ok,t37417_ok,t37418_ok]
  decide +kernel
def t17541 : CertTree := (.advance 4 6 t37413)
theorem t17541_ok : checkTreeNode 11 72 7 [2,0,4,0,1,6,5,0,0,3] [] [] t17541 = true := by
  dsimp only [t17541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37413_ok]
  decide +kernel
def t17540 : CertTree := (.dual 8 [(1,p 0xaaa520e3c731439881cc3162882),(1,p 0xaa2420e)] [])
theorem t17540_ok : checkTreeNode 11 72 7 [2,0,4,6,1,0,5,0,0,3] [] [] t17540 = true := by
  decide +kernel
def t17539 : CertTree := (.branch false t37408 [(3,t37409),(5,t37410),(7,t37411),(8,t37412)])
theorem t17539_ok : checkTreeNode 11 72 7 [2,6,4,0,1,0,5,0,0,3] [] [] t17539 = true := by
  dsimp only [t17539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37408_ok,t37409_ok,t37410_ok,t37411_ok,t37412_ok]
  decide +kernel
def t17538 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t17538_ok : checkTreeNode 11 72 7 [2,0,4,0,1,0,5,0,0,3] [6] [] t17538 = true := by
  decide +kernel
def t17537 : CertTree := (.branch false t37402 [(1,t37403),(3,t37404),(6,t37405),(7,t37406),(8,t37407)])
theorem t17537_ok : checkTreeNode 11 72 7 [2,0,4,0,1,5,0,0,0,3] [] [] t17537 = true := by
  dsimp only [t17537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37402_ok,t37403_ok,t37404_ok,t37405_ok,t37406_ok,t37407_ok]
  decide +kernel
def t17536 : CertTree := (.conflictDup 1 3 8 10)
theorem t17536_ok : checkTreeNode 11 72 7 [2,5,4,0,1,0,0,0,6,3] [] [] t17536 = true := by
  decide +kernel
def t17535 : CertTree := (.advance 0 2 t37401)
theorem t17535_ok : checkTreeNode 11 72 7 [2,5,4,0,1,0,0,6,0,3] [] [] t17535 = true := by
  dsimp only [t17535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37401_ok]
  decide +kernel
def t17534 : CertTree := (.advance 0 2 t37400)
theorem t17534_ok : checkTreeNode 11 72 7 [2,5,4,0,1,0,6,0,0,3] [] [] t17534 = true := by
  dsimp only [t17534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37400_ok]
  decide +kernel
def t17533 : CertTree := (.conflictDup 0 2 4 6)
theorem t17533_ok : checkTreeNode 11 72 7 [2,5,4,0,1,6,0,0,0,3] [] [] t17533 = true := by
  decide +kernel
def t17532 : CertTree := (.conflictDup 0 2 3 5)
theorem t17532_ok : checkTreeNode 11 72 7 [2,5,4,6,1,0,0,0,0,3] [] [] t17532 = true := by
  decide +kernel
def t17531 : CertTree := (.dual 30 [(1,p 0x1555554831478c41852082902),(2,p 0x1555544731468a41842082102),(2,p 0x1554f3c63142908),(1,p 0x52523c63182108)] [])
theorem t17531_ok : checkTreeNode 11 72 7 [2,5,4,0,1,0,0,0,0,3] [6] [] t17531 = true := by
  decide +kernel
def t6230 : CertTree := (.branch false t17550 [(1,t17551),(3,t17552),(5,t17553),(6,t17554),(7,t17555)])
theorem t6230_ok : checkTreeNode 11 72 6 [2,0,4,0,1,0,0,0,5,3] [] [] t6230 = true := by
  dsimp only [t6230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17550_ok,t17551_ok,t17552_ok,t17553_ok,t17554_ok,t17555_ok]
  decide +kernel
def t6229 : CertTree := (.branch false t17544 [(1,t17545),(3,t17546),(5,t17547),(6,t17548),(8,t17549)])
theorem t6229_ok : checkTreeNode 11 72 6 [2,0,4,0,1,0,0,5,0,3] [] [] t6229 = true := by
  dsimp only [t6229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17544_ok,t17545_ok,t17546_ok,t17547_ok,t17548_ok,t17549_ok]
  decide +kernel
def t6228 : CertTree := (.branch false t17538 [(1,t17539),(3,t17540),(5,t17541),(7,t17542),(8,t17543)])
theorem t6228_ok : checkTreeNode 11 72 6 [2,0,4,0,1,0,5,0,0,3] [] [] t6228 = true := by
  dsimp only [t6228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17538_ok,t17539_ok,t17540_ok,t17541_ok,t17542_ok,t17543_ok]
  decide +kernel
def t6227 : CertTree := (.advance 4 6 t17537)
theorem t6227_ok : checkTreeNode 11 72 6 [2,0,4,0,1,5,0,0,0,3] [] [] t6227 = true := by
  dsimp only [t6227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17537_ok]
  decide +kernel
def t6226 : CertTree := (.dual 10000 [(312,p 0x15555548314398818c3162882),(938,p 0x155553c7314398818c3162882),(1875,p 0x4a52)] [])
theorem t6226_ok : checkTreeNode 11 72 6 [2,0,4,5,1,0,0,0,0,3] [] [] t6226 = true := by
  decide +kernel
def t6225 : CertTree := (.branch false t17531 [(3,t17532),(5,t17533),(6,t17534),(7,t17535),(8,t17536)])
theorem t6225_ok : checkTreeNode 11 72 6 [2,5,4,0,1,0,0,0,0,3] [] [] t6225 = true := by
  dsimp only [t6225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17531_ok,t17532_ok,t17533_ok,t17534_ok,t17535_ok,t17536_ok]
  decide +kernel
def t6224 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f1883162882),(2,p 0x2aaaa88e628d1483122082),(2,p 0xaaa79e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t6224_ok : checkTreeNode 11 72 6 [2,0,4,0,1,0,0,0,0,3] [5] [] t6224 = true := by
  decide +kernel
def t1727 : CertTree := (.branch false t6224 [(1,t6225),(3,t6226),(5,t6227),(6,t6228),(7,t6229),(8,t6230)])
theorem t1727_ok : checkTreeNode 11 72 5 [2,0,4,0,1,0,0,0,0,3] [] [] t1727 = true := by
  dsimp only [t1727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6224_ok,t6225_ok,t6226_ok,t6227_ok,t6228_ok,t6229_ok,t6230_ok]
  decide +kernel
end Pure11L72
