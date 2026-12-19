import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229390 : CertTree := (.conflictDup 1 4 6 10)
theorem t229390_ok : checkTreeNode 11 72 17 [2,1,9,16,4,13,7,8,6,5] [] [] t229390 = true := by
  decide +kernel
def t229389 : CertTree := (.dual 1 [] [])
theorem t229389_ok : checkTreeNode 11 72 17 [2,1,9,0,4,13,7,8,6,5] [16] [] t229389 = true := by
  decide +kernel
def t227480 : CertTree := (.branch false t229389 [(3,t229390)])
theorem t227480_ok : checkTreeNode 11 72 16 [2,1,9,0,4,13,7,8,6,5] [] [] t227480 = true := by
  dsimp only [t227480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229389_ok,t229390_ok]
  decide +kernel
def t223900 : CertTree := (.advance 6 8 t227480)
theorem t223900_ok : checkTreeNode 11 72 15 [2,1,9,0,4,13,7,8,6,5] [] [] t223900 = true := by
  dsimp only [t223900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227480_ok]
  decide +kernel
def t223899 : CertTree := (.conflictDup 1 4 7 10)
theorem t223899_ok : checkTreeNode 11 72 15 [2,1,7,14,4,9,12,6,11,5] [] [] t223899 = true := by
  decide +kernel
def t223898 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t223898_ok : checkTreeNode 11 72 15 [2,1,7,0,4,9,12,6,11,5] [14] [] t223898 = true := by
  decide +kernel
def t215396 : CertTree := (.advance 7 9 t223900)
theorem t215396_ok : checkTreeNode 11 72 14 [2,1,9,0,4,13,7,8,6,5] [] [] t215396 = true := by
  dsimp only [t215396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223900_ok]
  decide +kernel
def t215395 : CertTree := (.conflictDup 2 5 6 10)
theorem t215395_ok : checkTreeNode 11 72 14 [2,1,9,13,4,0,7,8,6,5] [] [] t215395 = true := by
  decide +kernel
def t215394 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t215394_ok : checkTreeNode 11 72 14 [2,1,9,0,4,0,7,8,6,5] [13] [] t215394 = true := by
  decide +kernel
def t215393 : CertTree := (.conflictDup 4 7 7 9)
theorem t215393_ok : checkTreeNode 11 72 14 [2,1,9,0,4,7,8,6,13,5] [] [] t215393 = true := by
  decide +kernel
def t215392 : CertTree := (.conflictDup 0 4 4 8)
theorem t215392_ok : checkTreeNode 11 72 14 [2,1,9,13,4,7,8,6,0,5] [] [] t215392 = true := by
  decide +kernel
def t215391 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t215391_ok : checkTreeNode 11 72 14 [2,1,9,0,4,7,8,6,0,5] [13] [] t215391 = true := by
  decide +kernel
def t215390 : CertTree := (.conflictDup 1 3 8 10)
theorem t215390_ok : checkTreeNode 11 72 14 [2,1,13,8,4,7,10,6,9,5] [] [] t215390 = true := by
  decide +kernel
def t215389 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215389_ok : checkTreeNode 11 72 14 [2,1,0,8,4,7,10,6,9,5] [13] [] t215389 = true := by
  decide +kernel
def t215388 : CertTree := (.conflictDup 1 3 8 10)
theorem t215388_ok : checkTreeNode 11 72 14 [2,1,13,7,4,8,10,6,9,5] [] [] t215388 = true := by
  decide +kernel
def t215387 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215387_ok : checkTreeNode 11 72 14 [2,1,0,7,4,8,10,6,9,5] [13] [] t215387 = true := by
  decide +kernel
def t215386 : CertTree := (.conflictDup 2 4 7 10)
theorem t215386_ok : checkTreeNode 11 72 14 [2,1,7,13,4,12,11,6,9,5] [] [] t215386 = true := by
  decide +kernel
def t215385 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t215385_ok : checkTreeNode 11 72 14 [2,1,7,0,4,12,11,6,9,5] [13] [] t215385 = true := by
  decide +kernel
def t215384 : CertTree := (.branch false t223898 [(3,t223899)])
theorem t215384_ok : checkTreeNode 11 72 14 [2,1,7,0,4,9,12,6,11,5] [] [] t215384 = true := by
  dsimp only [t215384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223898_ok,t223899_ok]
  decide +kernel
def t197956 : CertTree := (.branch false t215394 [(3,t215395),(5,t215396)])
theorem t197956_ok : checkTreeNode 11 72 13 [2,1,9,0,4,0,7,8,6,5] [] [] t197956 = true := by
  dsimp only [t197956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215394_ok,t215395_ok,t215396_ok]
  decide +kernel
def t197955 : CertTree := (.conflictDup 4 6 7 9)
theorem t197955_ok : checkTreeNode 11 72 13 [2,1,8,0,4,12,7,6,10,5] [] [] t197955 = true := by
  decide +kernel
def t197954 : CertTree := (.conflictDup 1 4 7 10)
theorem t197954_ok : checkTreeNode 11 72 13 [2,1,8,12,4,0,7,6,10,5] [] [] t197954 = true := by
  decide +kernel
def t197953 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t197953_ok : checkTreeNode 11 72 13 [2,1,8,0,4,0,7,6,10,5] [12] [] t197953 = true := by
  decide +kernel
def t197952 : CertTree := (.conflictDup 5 7 8 10)
theorem t197952_ok : checkTreeNode 11 72 13 [2,1,8,0,4,10,7,6,12,5] [] [] t197952 = true := by
  decide +kernel
def t197951 : CertTree := (.conflictDup 0 4 5 8)
theorem t197951_ok : checkTreeNode 11 72 13 [2,1,8,12,4,10,7,6,0,5] [] [] t197951 = true := by
  decide +kernel
def t197950 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t197950_ok : checkTreeNode 11 72 13 [2,1,8,0,4,10,7,6,0,5] [12] [] t197950 = true := by
  decide +kernel
def t197949 : CertTree := (.branch false t215391 [(3,t215392),(8,t215393)])
theorem t197949_ok : checkTreeNode 11 72 13 [2,1,9,0,4,7,8,6,0,5] [] [] t197949 = true := by
  dsimp only [t197949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215391_ok,t215392_ok,t215393_ok]
  decide +kernel
def t197948 : CertTree := (.branch false t215389 [(2,t215390)])
theorem t197948_ok : checkTreeNode 11 72 13 [2,1,0,8,4,7,10,6,9,5] [] [] t197948 = true := by
  dsimp only [t197948, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215389_ok,t215390_ok]
  decide +kernel
def t197947 : CertTree := (.branch false t215387 [(2,t215388)])
theorem t197947_ok : checkTreeNode 11 72 13 [2,1,0,7,4,8,10,6,9,5] [] [] t197947 = true := by
  dsimp only [t197947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215387_ok,t215388_ok]
  decide +kernel
def t197946 : CertTree := (.branch false t215385 [(3,t215386)])
theorem t197946_ok : checkTreeNode 11 72 13 [2,1,7,0,4,12,11,6,9,5] [] [] t197946 = true := by
  dsimp only [t197946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215385_ok,t215386_ok]
  decide +kernel
def t197945 : CertTree := (.conflictDup 1 4 7 10)
theorem t197945_ok : checkTreeNode 11 72 13 [2,1,7,12,4,0,11,6,9,5] [] [] t197945 = true := by
  decide +kernel
def t197944 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t197944_ok : checkTreeNode 11 72 13 [2,1,7,0,4,0,11,6,9,5] [12] [] t197944 = true := by
  decide +kernel
def t197943 : CertTree := (.conflictDup 4 6 8 10)
theorem t197943_ok : checkTreeNode 11 72 13 [2,1,7,0,4,12,9,6,11,5] [] [] t197943 = true := by
  decide +kernel
def t197942 : CertTree := (.conflictDup 3 5 8 10)
theorem t197942_ok : checkTreeNode 11 72 13 [2,1,7,12,4,0,9,6,11,5] [] [] t197942 = true := by
  decide +kernel
def t197941 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t197941_ok : checkTreeNode 11 72 13 [2,1,7,0,4,0,9,6,11,5] [12] [] t197941 = true := by
  decide +kernel
def t197940 : CertTree := (.advance 4 6 t215384)
theorem t197940_ok : checkTreeNode 11 72 13 [2,1,7,0,4,9,12,6,11,5] [] [] t197940 = true := by
  dsimp only [t197940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215384_ok]
  decide +kernel
def t197939 : CertTree := (.conflictDup 3 5 8 10)
theorem t197939_ok : checkTreeNode 11 72 13 [2,1,7,12,4,9,0,6,11,5] [] [] t197939 = true := by
  decide +kernel
def t197938 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t197938_ok : checkTreeNode 11 72 13 [2,1,7,0,4,9,0,6,11,5] [12] [] t197938 = true := by
  decide +kernel
def t197937 : CertTree := (.conflictDup 6 8 8 10)
theorem t197937_ok : checkTreeNode 11 72 13 [2,1,7,0,4,9,11,6,12,5] [] [] t197937 = true := by
  decide +kernel
def t197936 : CertTree := (.conflictDup 0 5 5 8)
theorem t197936_ok : checkTreeNode 11 72 13 [2,1,7,12,4,9,11,6,0,5] [] [] t197936 = true := by
  decide +kernel
def t197935 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t197935_ok : checkTreeNode 11 72 13 [2,1,7,0,4,9,11,6,0,5] [12] [] t197935 = true := by
  decide +kernel
def t170083 : CertTree := (.conflictDup 2 4 7 9)
theorem t170083_ok : checkTreeNode 11 72 12 [2,1,11,6,8,4,9,7,10,5] [] [] t170083 = true := by
  decide +kernel
def t170082 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t170082_ok : checkTreeNode 11 72 12 [2,1,0,6,8,4,9,7,10,5] [11] [] t170082 = true := by
  decide +kernel
def t169993 : CertTree := (.advance 0 3 t197956)
theorem t169993_ok : checkTreeNode 11 72 12 [2,1,9,0,4,0,7,8,6,5] [] [] t169993 = true := by
  dsimp only [t169993, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197956_ok]
  decide +kernel
def t169992 : CertTree := (.branch false t197953 [(3,t197954),(5,t197955)])
theorem t169992_ok : checkTreeNode 11 72 12 [2,1,8,0,4,0,7,6,10,5] [] [] t169992 = true := by
  dsimp only [t169992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197953_ok,t197954_ok,t197955_ok]
  decide +kernel
def t169991 : CertTree := (.branch false t197950 [(3,t197951),(8,t197952)])
theorem t169991_ok : checkTreeNode 11 72 12 [2,1,8,0,4,10,7,6,0,5] [] [] t169991 = true := by
  dsimp only [t169991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197950_ok,t197951_ok,t197952_ok]
  decide +kernel
def t169990 : CertTree := (.advance 0 3 t197949)
theorem t169990_ok : checkTreeNode 11 72 12 [2,1,9,0,4,7,8,6,0,5] [] [] t169990 = true := by
  dsimp only [t169990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197949_ok]
  decide +kernel
def t169989 : CertTree := (.advance 3 5 t197948)
theorem t169989_ok : checkTreeNode 11 72 12 [2,1,0,8,4,7,10,6,9,5] [] [] t169989 = true := by
  dsimp only [t169989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197948_ok]
  decide +kernel
def t169988 : CertTree := (.advance 4 6 t197947)
theorem t169988_ok : checkTreeNode 11 72 12 [2,1,0,7,4,8,10,6,9,5] [] [] t169988 = true := by
  dsimp only [t169988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197947_ok]
  decide +kernel
def t169987 : CertTree := (.branch false t197944 [(3,t197945),(5,t197946)])
theorem t169987_ok : checkTreeNode 11 72 12 [2,1,7,0,4,0,11,6,9,5] [] [] t169987 = true := by
  dsimp only [t169987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197944_ok,t197945_ok,t197946_ok]
  decide +kernel
def t169986 : CertTree := (.conflictDup 4 6 7 9)
theorem t169986_ok : checkTreeNode 11 72 12 [2,1,7,0,4,11,0,6,9,5] [] [] t169986 = true := by
  decide +kernel
def t169985 : CertTree := (.conflictDup 3 5 7 9)
theorem t169985_ok : checkTreeNode 11 72 12 [2,1,7,11,4,0,0,6,9,5] [] [] t169985 = true := by
  decide +kernel
def t169984 : CertTree := (.dual 30 [(1,p 0x1554831478c41852082902),(2,p 0x1544731468a41842082102),(2,p 0xf3c63142908),(1,p 0x3c63182108)] [])
theorem t169984_ok : checkTreeNode 11 72 12 [2,1,7,0,4,0,0,6,9,5] [11] [] t169984 = true := by
  decide +kernel
def t169983 : CertTree := (.branch false t197941 [(3,t197942),(5,t197943)])
theorem t169983_ok : checkTreeNode 11 72 12 [2,1,7,0,4,0,9,6,11,5] [] [] t169983 = true := by
  dsimp only [t169983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197941_ok,t197942_ok,t197943_ok]
  decide +kernel
def t169982 : CertTree := (.conflictDup 4 6 6 8)
theorem t169982_ok : checkTreeNode 11 72 12 [2,1,7,0,4,11,9,6,0,5] [] [] t169982 = true := by
  decide +kernel
def t169981 : CertTree := (.conflictDup 3 5 6 8)
theorem t169981_ok : checkTreeNode 11 72 12 [2,1,7,11,4,0,9,6,0,5] [] [] t169981 = true := by
  decide +kernel
def t169980 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t169980_ok : checkTreeNode 11 72 12 [2,1,7,0,4,0,9,6,0,5] [11] [] t169980 = true := by
  decide +kernel
def t169979 : CertTree := (.branch false t197938 [(3,t197939),(6,t197940)])
theorem t169979_ok : checkTreeNode 11 72 12 [2,1,7,0,4,9,0,6,11,5] [] [] t169979 = true := by
  dsimp only [t169979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197938_ok,t197939_ok,t197940_ok]
  decide +kernel
def t169978 : CertTree := (.branch false t197935 [(3,t197936),(8,t197937)])
theorem t169978_ok : checkTreeNode 11 72 12 [2,1,7,0,4,9,11,6,0,5] [] [] t169978 = true := by
  dsimp only [t169978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197935_ok,t197936_ok,t197937_ok]
  decide +kernel
def t169977 : CertTree := (.dual 10001 [(1667,p 0x2a525044839839ca),(833,p 0x1529281e39cc)] [])
theorem t169977_ok : checkTreeNode 11 72 12 [2,1,7,11,4,9,0,6,0,5] [] [] t169977 = true := by
  decide +kernel
def t169976 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t169976_ok : checkTreeNode 11 72 12 [2,1,7,0,4,9,0,6,0,5] [11] [] t169976 = true := by
  decide +kernel
def t133715 : CertTree := (.conflictDup 3 6 7 10)
theorem t133715_ok : checkTreeNode 11 72 11 [2,1,0,6,10,4,9,8,7,5] [] [] t133715 = true := by
  decide +kernel
def t133714 : CertTree := (.conflictDup 1 4 6 8)
theorem t133714_ok : checkTreeNode 11 72 11 [2,1,10,6,0,4,9,8,7,5] [] [] t133714 = true := by
  decide +kernel
def t133713 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133713_ok : checkTreeNode 11 72 11 [2,1,0,6,0,4,9,8,7,5] [10] [] t133713 = true := by
  decide +kernel
def t133712 : CertTree := (.conflictDup 4 6 8 10)
theorem t133712_ok : checkTreeNode 11 72 11 [2,1,0,6,10,4,8,7,9,5] [] [] t133712 = true := by
  decide +kernel
def t133711 : CertTree := (.conflictDup 2 4 7 9)
theorem t133711_ok : checkTreeNode 11 72 11 [2,1,10,6,0,4,8,7,9,5] [] [] t133711 = true := by
  decide +kernel
def t133710 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133710_ok : checkTreeNode 11 72 11 [2,1,0,6,0,4,8,7,9,5] [10] [] t133710 = true := by
  decide +kernel
def t133709 : CertTree := (.branch false t170082 [(2,t170083)])
theorem t133709_ok : checkTreeNode 11 72 11 [2,1,0,6,8,4,9,7,10,5] [] [] t133709 = true := by
  dsimp only [t133709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170082_ok,t170083_ok]
  decide +kernel
def t133708 : CertTree := (.conflictDup 2 4 6 8)
theorem t133708_ok : checkTreeNode 11 72 11 [2,1,10,6,8,4,9,7,0,5] [] [] t133708 = true := by
  decide +kernel
def t133707 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t133707_ok : checkTreeNode 11 72 11 [2,1,0,6,8,4,9,7,0,5] [10] [] t133707 = true := by
  decide +kernel
def t133706 : CertTree := (.conflictDup 3 5 6 8)
theorem t133706_ok : checkTreeNode 11 72 11 [2,1,0,6,10,4,7,9,8,5] [] [] t133706 = true := by
  decide +kernel
def t133705 : CertTree := (.conflictDup 0 3 8 10)
theorem t133705_ok : checkTreeNode 11 72 11 [2,1,10,6,0,4,7,9,8,5] [] [] t133705 = true := by
  decide +kernel
def t133704 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133704_ok : checkTreeNode 11 72 11 [2,1,0,6,0,4,7,9,8,5] [10] [] t133704 = true := by
  decide +kernel
def t133703 : CertTree := (.conflictDup 4 6 8 10)
theorem t133703_ok : checkTreeNode 11 72 11 [2,1,0,6,10,4,7,8,9,5] [] [] t133703 = true := by
  decide +kernel
def t133702 : CertTree := (.conflictDup 1 4 7 9)
theorem t133702_ok : checkTreeNode 11 72 11 [2,1,10,6,0,4,7,8,9,5] [] [] t133702 = true := by
  decide +kernel
def t133701 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133701_ok : checkTreeNode 11 72 11 [2,1,0,6,0,4,7,8,9,5] [10] [] t133701 = true := by
  decide +kernel
def t133700 : CertTree := (.conflictDup 4 7 7 9)
theorem t133700_ok : checkTreeNode 11 72 11 [2,1,0,6,8,4,7,9,10,5] [] [] t133700 = true := by
  decide +kernel
def t133699 : CertTree := (.conflictDup 2 4 6 8)
theorem t133699_ok : checkTreeNode 11 72 11 [2,1,10,6,8,4,7,9,0,5] [] [] t133699 = true := by
  decide +kernel
def t133698 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t133698_ok : checkTreeNode 11 72 11 [2,1,0,6,8,4,7,9,0,5] [10] [] t133698 = true := by
  decide +kernel
def t133697 : CertTree := (.conflictDup 4 7 7 9)
theorem t133697_ok : checkTreeNode 11 72 11 [2,1,0,6,7,4,8,10,9,5] [] [] t133697 = true := by
  decide +kernel
def t133696 : CertTree := (.conflictDup 0 4 4 7)
theorem t133696_ok : checkTreeNode 11 72 11 [2,1,10,6,7,4,8,0,9,5] [] [] t133696 = true := by
  decide +kernel
def t133695 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t133695_ok : checkTreeNode 11 72 11 [2,1,0,6,7,4,8,0,9,5] [10] [] t133695 = true := by
  decide +kernel
def t133491 : CertTree := (.conflictDup 3 6 6 9)
theorem t133491_ok : checkTreeNode 11 72 11 [2,1,0,10,4,8,9,7,6,5] [] [] t133491 = true := by
  decide +kernel
def t133490 : CertTree := (.conflictDup 1 3 8 10)
theorem t133490_ok : checkTreeNode 11 72 11 [2,1,10,0,4,8,9,7,6,5] [] [] t133490 = true := by
  decide +kernel
def t133489 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t133489_ok : checkTreeNode 11 72 11 [2,1,0,0,4,8,9,7,6,5] [10] [] t133489 = true := by
  decide +kernel
def t133488 : CertTree := (.conflictDup 3 6 6 9)
theorem t133488_ok : checkTreeNode 11 72 11 [2,1,0,8,4,10,9,7,6,5] [] [] t133488 = true := by
  decide +kernel
def t133487 : CertTree := (.conflictDup 1 3 8 10)
theorem t133487_ok : checkTreeNode 11 72 11 [2,1,10,8,4,0,9,7,6,5] [] [] t133487 = true := by
  decide +kernel
def t133486 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133486_ok : checkTreeNode 11 72 11 [2,1,0,8,4,0,9,7,6,5] [10] [] t133486 = true := by
  decide +kernel
def t133485 : CertTree := (.conflictDup 3 5 7 9)
theorem t133485_ok : checkTreeNode 11 72 11 [2,1,0,10,4,9,7,8,6,5] [] [] t133485 = true := by
  decide +kernel
def t133484 : CertTree := (.conflictDup 1 3 8 10)
theorem t133484_ok : checkTreeNode 11 72 11 [2,1,10,0,4,9,7,8,6,5] [] [] t133484 = true := by
  decide +kernel
def t133483 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t133483_ok : checkTreeNode 11 72 11 [2,1,0,0,4,9,7,8,6,5] [10] [] t133483 = true := by
  decide +kernel
def t133482 : CertTree := (.conflictDup 4 6 7 9)
theorem t133482_ok : checkTreeNode 11 72 11 [2,1,0,9,4,10,7,8,6,5] [] [] t133482 = true := by
  decide +kernel
def t133481 : CertTree := (.conflictDup 1 3 8 10)
theorem t133481_ok : checkTreeNode 11 72 11 [2,1,10,9,4,0,7,8,6,5] [] [] t133481 = true := by
  decide +kernel
def t133480 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133480_ok : checkTreeNode 11 72 11 [2,1,0,9,4,0,7,8,6,5] [10] [] t133480 = true := by
  decide +kernel
def t133479 : CertTree := (.advance 8 10 t169993)
theorem t133479_ok : checkTreeNode 11 72 11 [2,1,9,0,4,0,7,8,6,5] [] [] t133479 = true := by
  dsimp only [t133479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169993_ok]
  decide +kernel
def t133478 : CertTree := (.conflictDup 3 6 7 10)
theorem t133478_ok : checkTreeNode 11 72 11 [2,1,0,9,4,8,7,10,6,5] [] [] t133478 = true := by
  decide +kernel
def t133477 : CertTree := (.conflictDup 1 3 8 10)
theorem t133477_ok : checkTreeNode 11 72 11 [2,1,10,9,4,8,7,0,6,5] [] [] t133477 = true := by
  decide +kernel
def t133476 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t133476_ok : checkTreeNode 11 72 11 [2,1,0,9,4,8,7,0,6,5] [10] [] t133476 = true := by
  decide +kernel
def t133475 : CertTree := (.conflictDup 3 6 6 9)
theorem t133475_ok : checkTreeNode 11 72 11 [2,1,0,8,4,10,7,9,6,5] [] [] t133475 = true := by
  decide +kernel
def t133474 : CertTree := (.conflictDup 1 3 8 10)
theorem t133474_ok : checkTreeNode 11 72 11 [2,1,10,8,4,0,7,9,6,5] [] [] t133474 = true := by
  decide +kernel
def t133473 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133473_ok : checkTreeNode 11 72 11 [2,1,0,8,4,0,7,9,6,5] [10] [] t133473 = true := by
  decide +kernel
def t133472 : CertTree := (.conflictDup 3 6 7 10)
theorem t133472_ok : checkTreeNode 11 72 11 [2,1,0,8,4,9,7,10,6,5] [] [] t133472 = true := by
  decide +kernel
def t133471 : CertTree := (.conflictDup 1 3 8 10)
theorem t133471_ok : checkTreeNode 11 72 11 [2,1,10,8,4,9,7,0,6,5] [] [] t133471 = true := by
  decide +kernel
def t133470 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t133470_ok : checkTreeNode 11 72 11 [2,1,0,8,4,9,7,0,6,5] [10] [] t133470 = true := by
  decide +kernel
def t133469 : CertTree := (.conflictDup 4 6 8 10)
theorem t133469_ok : checkTreeNode 11 72 11 [2,1,0,8,4,10,7,6,9,5] [] [] t133469 = true := by
  decide +kernel
def t133468 : CertTree := (.conflictDup 2 5 6 9)
theorem t133468_ok : checkTreeNode 11 72 11 [2,1,10,8,4,0,7,6,9,5] [] [] t133468 = true := by
  decide +kernel
def t133467 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133467_ok : checkTreeNode 11 72 11 [2,1,0,8,4,0,7,6,9,5] [10] [] t133467 = true := by
  decide +kernel
def t133466 : CertTree := (.advance 0 3 t169992)
theorem t133466_ok : checkTreeNode 11 72 11 [2,1,8,0,4,0,7,6,10,5] [] [] t133466 = true := by
  dsimp only [t133466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169992_ok]
  decide +kernel
def t133465 : CertTree := (.advance 0 3 t169991)
theorem t133465_ok : checkTreeNode 11 72 11 [2,1,8,0,4,10,7,6,0,5] [] [] t133465 = true := by
  dsimp only [t133465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169991_ok]
  decide +kernel
def t133464 : CertTree := (.dual 6 [(1,p 0x54a4a0524e4473143188)] [])
theorem t133464_ok : checkTreeNode 11 72 11 [2,1,8,10,4,0,7,6,0,5] [] [] t133464 = true := by
  decide +kernel
def t133463 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t133463_ok : checkTreeNode 11 72 11 [2,1,8,0,4,0,7,6,0,5] [10] [] t133463 = true := by
  decide +kernel
def t133462 : CertTree := (.conflictDup 3 5 7 9)
theorem t133462_ok : checkTreeNode 11 72 11 [2,1,0,10,4,7,9,6,8,5] [] [] t133462 = true := by
  decide +kernel
def t133461 : CertTree := (.conflictDup 0 3 8 10)
theorem t133461_ok : checkTreeNode 11 72 11 [2,1,10,0,4,7,9,6,8,5] [] [] t133461 = true := by
  decide +kernel
def t133460 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t133460_ok : checkTreeNode 11 72 11 [2,1,0,0,4,7,9,6,8,5] [10] [] t133460 = true := by
  decide +kernel
def t133459 : CertTree := (.conflictDup 5 7 8 10)
theorem t133459_ok : checkTreeNode 11 72 11 [2,1,0,9,4,7,8,6,10,5] [] [] t133459 = true := by
  decide +kernel
def t133458 : CertTree := (.conflictDup 2 4 4 7)
theorem t133458_ok : checkTreeNode 11 72 11 [2,1,10,9,4,7,8,6,0,5] [] [] t133458 = true := by
  decide +kernel
def t133457 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t133457_ok : checkTreeNode 11 72 11 [2,1,0,9,4,7,8,6,0,5] [10] [] t133457 = true := by
  decide +kernel
def t133456 : CertTree := (.advance 4 6 t169990)
theorem t133456_ok : checkTreeNode 11 72 11 [2,1,9,0,4,7,8,6,0,5] [] [] t133456 = true := by
  dsimp only [t133456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169990_ok]
  decide +kernel
def t133455 : CertTree := (.advance 4 6 t169989)
theorem t133455_ok : checkTreeNode 11 72 11 [2,1,0,8,4,7,10,6,9,5] [] [] t133455 = true := by
  dsimp only [t133455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169989_ok]
  decide +kernel
def t133454 : CertTree := (.conflictDup 1 3 4 6)
theorem t133454_ok : checkTreeNode 11 72 11 [2,1,10,8,4,7,0,6,9,5] [] [] t133454 = true := by
  decide +kernel
def t133453 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t133453_ok : checkTreeNode 11 72 11 [2,1,0,8,4,7,0,6,9,5] [10] [] t133453 = true := by
  decide +kernel
def t133452 : CertTree := (.conflictDup 6 8 8 10)
theorem t133452_ok : checkTreeNode 11 72 11 [2,1,0,8,4,7,9,6,10,5] [] [] t133452 = true := by
  decide +kernel
def t133451 : CertTree := (.conflictDup 2 5 5 8)
theorem t133451_ok : checkTreeNode 11 72 11 [2,1,10,8,4,7,9,6,0,5] [] [] t133451 = true := by
  decide +kernel
def t133450 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t133450_ok : checkTreeNode 11 72 11 [2,1,0,8,4,7,9,6,0,5] [10] [] t133450 = true := by
  decide +kernel
def t133449 : CertTree := (.conflictDup 5 7 7 10)
theorem t133449_ok : checkTreeNode 11 72 11 [2,1,0,7,4,10,9,6,8,5] [] [] t133449 = true := by
  decide +kernel
def t133448 : CertTree := (.conflictDup 0 3 8 10)
theorem t133448_ok : checkTreeNode 11 72 11 [2,1,10,7,4,0,9,6,8,5] [] [] t133448 = true := by
  decide +kernel
def t133447 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t133447_ok : checkTreeNode 11 72 11 [2,1,0,7,4,0,9,6,8,5] [10] [] t133447 = true := by
  decide +kernel
def t133446 : CertTree := (.conflictDup 4 7 7 10)
theorem t133446_ok : checkTreeNode 11 72 11 [2,1,0,7,4,9,8,6,10,5] [] [] t133446 = true := by
  decide +kernel
def t133445 : CertTree := (.conflictDup 2 4 5 7)
theorem t133445_ok : checkTreeNode 11 72 11 [2,1,10,7,4,9,8,6,0,5] [] [] t133445 = true := by
  decide +kernel
def t133444 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t133444_ok : checkTreeNode 11 72 11 [2,1,0,7,4,9,8,6,0,5] [10] [] t133444 = true := by
  decide +kernel
def t133443 : CertTree := (.advance 3 5 t169988)
theorem t133443_ok : checkTreeNode 11 72 11 [2,1,0,7,4,8,10,6,9,5] [] [] t133443 = true := by
  dsimp only [t133443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169988_ok]
  decide +kernel
def t133442 : CertTree := (.conflictDup 0 4 7 10)
theorem t133442_ok : checkTreeNode 11 72 11 [2,1,10,7,4,8,0,6,9,5] [] [] t133442 = true := by
  decide +kernel
def t133441 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t133441_ok : checkTreeNode 11 72 11 [2,1,0,7,4,8,0,6,9,5] [10] [] t133441 = true := by
  decide +kernel
def t133440 : CertTree := (.conflictDup 6 8 8 10)
theorem t133440_ok : checkTreeNode 11 72 11 [2,1,0,7,4,8,9,6,10,5] [] [] t133440 = true := by
  decide +kernel
def t133439 : CertTree := (.conflictDup 2 4 5 7)
theorem t133439_ok : checkTreeNode 11 72 11 [2,1,10,7,4,8,9,6,0,5] [] [] t133439 = true := by
  decide +kernel
def t133438 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t133438_ok : checkTreeNode 11 72 11 [2,1,0,7,4,8,9,6,0,5] [10] [] t133438 = true := by
  decide +kernel
def t133437 : CertTree := (.branch false t169984 [(3,t169985),(5,t169986),(6,t169987)])
theorem t133437_ok : checkTreeNode 11 72 11 [2,1,7,0,4,0,0,6,9,5] [] [] t133437 = true := by
  dsimp only [t133437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169984_ok,t169985_ok,t169986_ok,t169987_ok]
  decide +kernel
def t133436 : CertTree := (.branch false t169980 [(3,t169981),(5,t169982),(8,t169983)])
theorem t133436_ok : checkTreeNode 11 72 11 [2,1,7,0,4,0,9,6,0,5] [] [] t133436 = true := by
  dsimp only [t133436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169980_ok,t169981_ok,t169982_ok,t169983_ok]
  decide +kernel
def t133435 : CertTree := (.branch false t169976 [(3,t169977),(6,t169978),(8,t169979)])
theorem t133435_ok : checkTreeNode 11 72 11 [2,1,7,0,4,9,0,6,0,5] [] [] t133435 = true := by
  dsimp only [t133435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169976_ok,t169977_ok,t169978_ok,t169979_ok]
  decide +kernel
def t94246 : CertTree := (.branch false t133713 [(2,t133714),(4,t133715)])
theorem t94246_ok : checkTreeNode 11 72 10 [2,1,0,6,0,4,9,8,7,5] [] [] t94246 = true := by
  dsimp only [t94246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133713_ok,t133714_ok,t133715_ok]
  decide +kernel
def t94245 : CertTree := (.conflictDup 3 5 7 9)
theorem t94245_ok : checkTreeNode 11 72 10 [2,1,0,6,9,4,0,8,7,5] [] [] t94245 = true := by
  decide +kernel
def t94244 : CertTree := (.conflictDup 0 3 8 10)
theorem t94244_ok : checkTreeNode 11 72 10 [2,1,9,6,0,4,0,8,7,5] [] [] t94244 = true := by
  decide +kernel
def t94243 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94243_ok : checkTreeNode 11 72 10 [2,1,0,6,0,4,0,8,7,5] [9] [] t94243 = true := by
  decide +kernel
def t94242 : CertTree := (.conflictDup 5 7 8 10)
theorem t94242_ok : checkTreeNode 11 72 10 [2,1,0,6,0,4,9,7,8,5] [] [] t94242 = true := by
  decide +kernel
def t94241 : CertTree := (.conflictDup 4 6 8 10)
theorem t94241_ok : checkTreeNode 11 72 10 [2,1,0,6,9,4,0,7,8,5] [] [] t94241 = true := by
  decide +kernel
def t94240 : CertTree := (.conflictDup 2 4 7 9)
theorem t94240_ok : checkTreeNode 11 72 10 [2,1,9,6,0,4,0,7,8,5] [] [] t94240 = true := by
  decide +kernel
def t94239 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94239_ok : checkTreeNode 11 72 10 [2,1,0,6,0,4,0,7,8,5] [9] [] t94239 = true := by
  decide +kernel
def t94238 : CertTree := (.branch false t133710 [(2,t133711),(4,t133712)])
theorem t94238_ok : checkTreeNode 11 72 10 [2,1,0,6,0,4,8,7,9,5] [] [] t94238 = true := by
  dsimp only [t94238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133710_ok,t133711_ok,t133712_ok]
  decide +kernel
def t94237 : CertTree := (.conflictDup 3 5 6 8)
theorem t94237_ok : checkTreeNode 11 72 10 [2,1,0,6,9,4,8,7,0,5] [] [] t94237 = true := by
  decide +kernel
def t94236 : CertTree := (.conflictDup 2 4 6 8)
theorem t94236_ok : checkTreeNode 11 72 10 [2,1,9,6,0,4,8,7,0,5] [] [] t94236 = true := by
  decide +kernel
def t94235 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t94235_ok : checkTreeNode 11 72 10 [2,1,0,6,0,4,8,7,0,5] [9] [] t94235 = true := by
  decide +kernel
def t94234 : CertTree := (.conflictDup 3 5 8 10)
theorem t94234_ok : checkTreeNode 11 72 10 [2,1,0,6,8,4,0,7,9,5] [] [] t94234 = true := by
  decide +kernel
def t94233 : CertTree := (.branch false t133707 [(2,t133708),(8,t133709)])
theorem t94233_ok : checkTreeNode 11 72 10 [2,1,0,6,8,4,9,7,0,5] [] [] t94233 = true := by
  dsimp only [t94233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133707_ok,t133708_ok,t133709_ok]
  decide +kernel
def t94232 : CertTree := (.conflictDup 0 3 4 6)
theorem t94232_ok : checkTreeNode 11 72 10 [2,1,9,6,8,4,0,7,0,5] [] [] t94232 = true := by
  decide +kernel
def t94231 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t94231_ok : checkTreeNode 11 72 10 [2,1,0,6,8,4,0,7,0,5] [9] [] t94231 = true := by
  decide +kernel
def t94230 : CertTree := (.branch false t133704 [(2,t133705),(4,t133706)])
theorem t94230_ok : checkTreeNode 11 72 10 [2,1,0,6,0,4,7,9,8,5] [] [] t94230 = true := by
  dsimp only [t94230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133704_ok,t133705_ok,t133706_ok]
  decide +kernel
def t94229 : CertTree := (.conflictDup 4 6 8 10)
theorem t94229_ok : checkTreeNode 11 72 10 [2,1,0,6,9,4,7,0,8,5] [] [] t94229 = true := by
  decide +kernel
def t94228 : CertTree := (.dual 2 [(2,p 0x8420294a)] [])
theorem t94228_ok : checkTreeNode 11 72 10 [2,1,9,6,0,4,7,0,8,5] [] [] t94228 = true := by
  decide +kernel
def t94227 : CertTree := (.dual 7 [(1,p 0x2a520e21061e39482c418820c2)] [])
theorem t94227_ok : checkTreeNode 11 72 10 [2,1,0,6,0,4,7,0,8,5] [9] [] t94227 = true := by
  decide +kernel
def t94226 : CertTree := (.branch false t133701 [(2,t133702),(4,t133703)])
theorem t94226_ok : checkTreeNode 11 72 10 [2,1,0,6,0,4,7,8,9,5] [] [] t94226 = true := by
  dsimp only [t94226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133701_ok,t133702_ok,t133703_ok]
  decide +kernel
def t94225 : CertTree := (.conflictDup 3 5 6 8)
theorem t94225_ok : checkTreeNode 11 72 10 [2,1,0,6,9,4,7,8,0,5] [] [] t94225 = true := by
  decide +kernel
def t94224 : CertTree := (.conflictDup 2 4 6 8)
theorem t94224_ok : checkTreeNode 11 72 10 [2,1,9,6,0,4,7,8,0,5] [] [] t94224 = true := by
  decide +kernel
def t94223 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t94223_ok : checkTreeNode 11 72 10 [2,1,0,6,0,4,7,8,0,5] [9] [] t94223 = true := by
  decide +kernel
def t94222 : CertTree := (.conflictDup 3 5 8 10)
theorem t94222_ok : checkTreeNode 11 72 10 [2,1,0,6,8,4,7,0,9,5] [] [] t94222 = true := by
  decide +kernel
def t94221 : CertTree := (.branch false t133698 [(2,t133699),(8,t133700)])
theorem t94221_ok : checkTreeNode 11 72 10 [2,1,0,6,8,4,7,9,0,5] [] [] t94221 = true := by
  dsimp only [t94221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133698_ok,t133699_ok,t133700_ok]
  decide +kernel
def t94220 : CertTree := (.conflictDup 0 3 4 6)
theorem t94220_ok : checkTreeNode 11 72 10 [2,1,9,6,8,4,7,0,0,5] [] [] t94220 = true := by
  decide +kernel
def t94219 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t94219_ok : checkTreeNode 11 72 10 [2,1,0,6,8,4,7,0,0,5] [9] [] t94219 = true := by
  decide +kernel
def t94218 : CertTree := (.conflictDup 3 6 7 9)
theorem t94218_ok : checkTreeNode 11 72 10 [2,1,0,6,7,4,0,8,9,5] [] [] t94218 = true := by
  decide +kernel
def t94217 : CertTree := (.conflictDup 3 6 6 8)
theorem t94217_ok : checkTreeNode 11 72 10 [2,1,0,6,7,4,9,8,0,5] [] [] t94217 = true := by
  decide +kernel
def t94216 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t94216_ok : checkTreeNode 11 72 10 [2,1,9,6,7,4,0,8,0,5] [] [] t94216 = true := by
  decide +kernel
def t94215 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t94215_ok : checkTreeNode 11 72 10 [2,1,0,6,7,4,0,8,0,5] [9] [] t94215 = true := by
  decide +kernel
def t94214 : CertTree := (.branch false t133695 [(2,t133696),(7,t133697)])
theorem t94214_ok : checkTreeNode 11 72 10 [2,1,0,6,7,4,8,0,9,5] [] [] t94214 = true := by
  dsimp only [t94214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133695_ok,t133696_ok,t133697_ok]
  decide +kernel
def t94213 : CertTree := (.conflictDup 3 6 6 8)
theorem t94213_ok : checkTreeNode 11 72 10 [2,1,0,6,7,4,8,9,0,5] [] [] t94213 = true := by
  decide +kernel
def t94212 : CertTree := (.conflictDup 0 3 5 7)
theorem t94212_ok : checkTreeNode 11 72 10 [2,1,9,6,7,4,8,0,0,5] [] [] t94212 = true := by
  decide +kernel
def t94211 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t94211_ok : checkTreeNode 11 72 10 [2,1,0,6,7,4,8,0,0,5] [9] [] t94211 = true := by
  decide +kernel
def t93947 : CertTree := (.conflictDup 4 6 7 9)
theorem t93947_ok : checkTreeNode 11 72 10 [2,1,0,0,4,9,8,7,6,5] [] [] t93947 = true := by
  decide +kernel
def t93946 : CertTree := (.conflictDup 3 5 7 9)
theorem t93946_ok : checkTreeNode 11 72 10 [2,1,0,9,4,0,8,7,6,5] [] [] t93946 = true := by
  decide +kernel
def t93945 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t93945_ok : checkTreeNode 11 72 10 [2,1,9,0,4,0,8,7,6,5] [] [] t93945 = true := by
  decide +kernel
def t93944 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t93944_ok : checkTreeNode 11 72 10 [2,1,0,0,4,0,8,7,6,5] [9] [] t93944 = true := by
  decide +kernel
def t93943 : CertTree := (.branch false t133489 [(2,t133490),(3,t133491)])
theorem t93943_ok : checkTreeNode 11 72 10 [2,1,0,0,4,8,9,7,6,5] [] [] t93943 = true := by
  dsimp only [t93943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133489_ok,t133490_ok,t133491_ok]
  decide +kernel
def t93942 : CertTree := (.conflictDup 3 5 7 9)
theorem t93942_ok : checkTreeNode 11 72 10 [2,1,0,9,4,8,0,7,6,5] [] [] t93942 = true := by
  decide +kernel
def t93941 : CertTree := (.conflictDup 0 3 4 6)
theorem t93941_ok : checkTreeNode 11 72 10 [2,1,9,0,4,8,0,7,6,5] [] [] t93941 = true := by
  decide +kernel
def t93940 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t93940_ok : checkTreeNode 11 72 10 [2,1,0,0,4,8,0,7,6,5] [9] [] t93940 = true := by
  decide +kernel
def t93939 : CertTree := (.branch false t133486 [(2,t133487),(5,t133488)])
theorem t93939_ok : checkTreeNode 11 72 10 [2,1,0,8,4,0,9,7,6,5] [] [] t93939 = true := by
  dsimp only [t93939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133486_ok,t133487_ok,t133488_ok]
  decide +kernel
def t93938 : CertTree := (.conflictDup 4 6 7 9)
theorem t93938_ok : checkTreeNode 11 72 10 [2,1,0,8,4,9,0,7,6,5] [] [] t93938 = true := by
  decide +kernel
def t93937 : CertTree := (.conflictDup 1 4 7 10)
theorem t93937_ok : checkTreeNode 11 72 10 [2,1,9,8,4,0,0,7,6,5] [] [] t93937 = true := by
  decide +kernel
def t93936 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t93936_ok : checkTreeNode 11 72 10 [2,1,0,8,4,0,0,7,6,5] [9] [] t93936 = true := by
  decide +kernel
def t93935 : CertTree := (.branch false t133483 [(2,t133484),(3,t133485)])
theorem t93935_ok : checkTreeNode 11 72 10 [2,1,0,0,4,9,7,8,6,5] [] [] t93935 = true := by
  dsimp only [t93935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133483_ok,t133484_ok,t133485_ok]
  decide +kernel
def t93934 : CertTree := (.branch false t133480 [(2,t133481),(5,t133482)])
theorem t93934_ok : checkTreeNode 11 72 10 [2,1,0,9,4,0,7,8,6,5] [] [] t93934 = true := by
  dsimp only [t93934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133480_ok,t133481_ok,t133482_ok]
  decide +kernel
def t93933 : CertTree := (.advance 1 3 t133479)
theorem t93933_ok : checkTreeNode 11 72 10 [2,1,9,0,4,0,7,8,6,5] [] [] t93933 = true := by
  dsimp only [t93933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133479_ok]
  decide +kernel
def t93932 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t93932_ok : checkTreeNode 11 72 10 [2,1,0,0,4,0,7,8,6,5] [9] [] t93932 = true := by
  decide +kernel
def t93931 : CertTree := (.conflictDup 5 7 7 9)
theorem t93931_ok : checkTreeNode 11 72 10 [2,1,0,0,4,8,7,9,6,5] [] [] t93931 = true := by
  decide +kernel
def t93930 : CertTree := (.branch false t133476 [(2,t133477),(7,t133478)])
theorem t93930_ok : checkTreeNode 11 72 10 [2,1,0,9,4,8,7,0,6,5] [] [] t93930 = true := by
  dsimp only [t93930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133476_ok,t133477_ok,t133478_ok]
  decide +kernel
def t93929 : CertTree := (.conflictDup 0 3 4 6)
theorem t93929_ok : checkTreeNode 11 72 10 [2,1,9,0,4,8,7,0,6,5] [] [] t93929 = true := by
  decide +kernel
def t93928 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t93928_ok : checkTreeNode 11 72 10 [2,1,0,0,4,8,7,0,6,5] [9] [] t93928 = true := by
  decide +kernel
def t93927 : CertTree := (.branch false t133473 [(2,t133474),(5,t133475)])
theorem t93927_ok : checkTreeNode 11 72 10 [2,1,0,8,4,0,7,9,6,5] [] [] t93927 = true := by
  dsimp only [t93927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133473_ok,t133474_ok,t133475_ok]
  decide +kernel
def t93926 : CertTree := (.branch false t133470 [(2,t133471),(7,t133472)])
theorem t93926_ok : checkTreeNode 11 72 10 [2,1,0,8,4,9,7,0,6,5] [] [] t93926 = true := by
  dsimp only [t93926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133470_ok,t133471_ok,t133472_ok]
  decide +kernel
def t93925 : CertTree := (.conflictDup 0 3 3 5)
theorem t93925_ok : checkTreeNode 11 72 10 [2,1,9,8,4,0,7,0,6,5] [] [] t93925 = true := by
  decide +kernel
def t93924 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t93924_ok : checkTreeNode 11 72 10 [2,1,0,8,4,0,7,0,6,5] [9] [] t93924 = true := by
  decide +kernel
def t93923 : CertTree := (.conflictDup 4 6 7 9)
theorem t93923_ok : checkTreeNode 11 72 10 [2,1,0,0,4,9,8,6,7,5] [] [] t93923 = true := by
  decide +kernel
def t93922 : CertTree := (.conflictDup 3 5 7 9)
theorem t93922_ok : checkTreeNode 11 72 10 [2,1,0,9,4,0,8,6,7,5] [] [] t93922 = true := by
  decide +kernel
def t93921 : CertTree := (.conflictDup 0 3 8 10)
theorem t93921_ok : checkTreeNode 11 72 10 [2,1,9,0,4,0,8,6,7,5] [] [] t93921 = true := by
  decide +kernel
def t93920 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t93920_ok : checkTreeNode 11 72 10 [2,1,0,0,4,0,8,6,7,5] [9] [] t93920 = true := by
  decide +kernel
def t93919 : CertTree := (.conflictDup 5 7 7 9)
theorem t93919_ok : checkTreeNode 11 72 10 [2,1,0,0,4,8,7,6,9,5] [] [] t93919 = true := by
  decide +kernel
def t93918 : CertTree := (.conflictDup 3 5 6 8)
theorem t93918_ok : checkTreeNode 11 72 10 [2,1,0,9,4,8,7,6,0,5] [] [] t93918 = true := by
  decide +kernel
def t93917 : CertTree := (.conflictDup 0 3 4 6)
theorem t93917_ok : checkTreeNode 11 72 10 [2,1,9,0,4,8,7,6,0,5] [] [] t93917 = true := by
  decide +kernel
def t93916 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t93916_ok : checkTreeNode 11 72 10 [2,1,0,0,4,8,7,6,0,5] [9] [] t93916 = true := by
  decide +kernel
def t93915 : CertTree := (.branch false t133467 [(2,t133468),(5,t133469)])
theorem t93915_ok : checkTreeNode 11 72 10 [2,1,0,8,4,0,7,6,9,5] [] [] t93915 = true := by
  dsimp only [t93915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133467_ok,t133468_ok,t133469_ok]
  decide +kernel
def t93914 : CertTree := (.conflictDup 4 6 6 8)
theorem t93914_ok : checkTreeNode 11 72 10 [2,1,0,8,4,9,7,6,0,5] [] [] t93914 = true := by
  decide +kernel
def t93913 : CertTree := (.conflictDup 0 3 3 5)
theorem t93913_ok : checkTreeNode 11 72 10 [2,1,9,8,4,0,7,6,0,5] [] [] t93913 = true := by
  decide +kernel
def t93912 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t93912_ok : checkTreeNode 11 72 10 [2,1,0,8,4,0,7,6,0,5] [9] [] t93912 = true := by
  decide +kernel
def t93911 : CertTree := (.branch false t133463 [(3,t133464),(5,t133465),(8,t133466)])
theorem t93911_ok : checkTreeNode 11 72 10 [2,1,8,0,4,0,7,6,0,5] [] [] t93911 = true := by
  dsimp only [t93911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133463_ok,t133464_ok,t133465_ok,t133466_ok]
  decide +kernel
def t93910 : CertTree := (.branch false t133460 [(2,t133461),(3,t133462)])
theorem t93910_ok : checkTreeNode 11 72 10 [2,1,0,0,4,7,9,6,8,5] [] [] t93910 = true := by
  dsimp only [t93910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133460_ok,t133461_ok,t133462_ok]
  decide +kernel
def t93909 : CertTree := (.conflictDup 3 5 8 10)
theorem t93909_ok : checkTreeNode 11 72 10 [2,1,0,9,4,7,0,6,8,5] [] [] t93909 = true := by
  decide +kernel
def t93908 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t93908_ok : checkTreeNode 11 72 10 [2,1,9,0,4,7,0,6,8,5] [] [] t93908 = true := by
  decide +kernel
def t93907 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t93907_ok : checkTreeNode 11 72 10 [2,1,0,0,4,7,0,6,8,5] [9] [] t93907 = true := by
  decide +kernel
def t93906 : CertTree := (.conflictDup 6 8 8 10)
theorem t93906_ok : checkTreeNode 11 72 10 [2,1,0,0,4,7,8,6,9,5] [] [] t93906 = true := by
  decide +kernel
def t93905 : CertTree := (.branch false t133457 [(2,t133458),(8,t133459)])
theorem t93905_ok : checkTreeNode 11 72 10 [2,1,0,9,4,7,8,6,0,5] [] [] t93905 = true := by
  dsimp only [t93905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133457_ok,t133458_ok,t133459_ok]
  decide +kernel
def t93904 : CertTree := (.advance 1 3 t133456)
theorem t93904_ok : checkTreeNode 11 72 10 [2,1,9,0,4,7,8,6,0,5] [] [] t93904 = true := by
  dsimp only [t93904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133456_ok]
  decide +kernel
def t93903 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t93903_ok : checkTreeNode 11 72 10 [2,1,0,0,4,7,8,6,0,5] [9] [] t93903 = true := by
  decide +kernel
def t93902 : CertTree := (.branch false t133453 [(2,t133454),(6,t133455)])
theorem t93902_ok : checkTreeNode 11 72 10 [2,1,0,8,4,7,0,6,9,5] [] [] t93902 = true := by
  dsimp only [t93902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133453_ok,t133454_ok,t133455_ok]
  decide +kernel
def t93901 : CertTree := (.branch false t133450 [(2,t133451),(8,t133452)])
theorem t93901_ok : checkTreeNode 11 72 10 [2,1,0,8,4,7,9,6,0,5] [] [] t93901 = true := by
  dsimp only [t93901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133450_ok,t133451_ok,t133452_ok]
  decide +kernel
def t93900 : CertTree := (.conflictDup 0 3 3 5)
theorem t93900_ok : checkTreeNode 11 72 10 [2,1,9,8,4,7,0,6,0,5] [] [] t93900 = true := by
  decide +kernel
def t93899 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t93899_ok : checkTreeNode 11 72 10 [2,1,0,8,4,7,0,6,0,5] [9] [] t93899 = true := by
  decide +kernel
def t93898 : CertTree := (.branch false t133447 [(2,t133448),(5,t133449)])
theorem t93898_ok : checkTreeNode 11 72 10 [2,1,0,7,4,0,9,6,8,5] [] [] t93898 = true := by
  dsimp only [t93898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133447_ok,t133448_ok,t133449_ok]
  decide +kernel
def t93897 : CertTree := (.conflictDup 4 6 8 10)
theorem t93897_ok : checkTreeNode 11 72 10 [2,1,0,7,4,9,0,6,8,5] [] [] t93897 = true := by
  decide +kernel
def t93896 : CertTree := (.conflictDup 0 4 7 10)
theorem t93896_ok : checkTreeNode 11 72 10 [2,1,9,7,4,0,0,6,8,5] [] [] t93896 = true := by
  decide +kernel
def t93895 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t93895_ok : checkTreeNode 11 72 10 [2,1,0,7,4,0,0,6,8,5] [9] [] t93895 = true := by
  decide +kernel
def t93894 : CertTree := (.conflictDup 6 8 8 10)
theorem t93894_ok : checkTreeNode 11 72 10 [2,1,0,7,4,0,8,6,9,5] [] [] t93894 = true := by
  decide +kernel
def t93893 : CertTree := (.branch false t133444 [(2,t133445),(8,t133446)])
theorem t93893_ok : checkTreeNode 11 72 10 [2,1,0,7,4,9,8,6,0,5] [] [] t93893 = true := by
  dsimp only [t93893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133444_ok,t133445_ok,t133446_ok]
  decide +kernel
def t93892 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t93892_ok : checkTreeNode 11 72 10 [2,1,9,7,4,0,8,6,0,5] [] [] t93892 = true := by
  decide +kernel
def t93891 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t93891_ok : checkTreeNode 11 72 10 [2,1,0,7,4,0,8,6,0,5] [9] [] t93891 = true := by
  decide +kernel
def t93890 : CertTree := (.branch false t133441 [(2,t133442),(6,t133443)])
theorem t93890_ok : checkTreeNode 11 72 10 [2,1,0,7,4,8,0,6,9,5] [] [] t93890 = true := by
  dsimp only [t93890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133441_ok,t133442_ok,t133443_ok]
  decide +kernel
def t93889 : CertTree := (.branch false t133438 [(2,t133439),(8,t133440)])
theorem t93889_ok : checkTreeNode 11 72 10 [2,1,0,7,4,8,9,6,0,5] [] [] t93889 = true := by
  dsimp only [t93889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133438_ok,t133439_ok,t133440_ok]
  decide +kernel
def t93888 : CertTree := (.conflictDup 0 3 4 6)
theorem t93888_ok : checkTreeNode 11 72 10 [2,1,9,7,4,8,0,6,0,5] [] [] t93888 = true := by
  decide +kernel
def t93887 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t93887_ok : checkTreeNode 11 72 10 [2,1,0,7,4,8,0,6,0,5] [9] [] t93887 = true := by
  decide +kernel
def t93886 : CertTree := (.advance 0 3 t133437)
theorem t93886_ok : checkTreeNode 11 72 10 [2,1,7,0,4,0,0,6,9,5] [] [] t93886 = true := by
  dsimp only [t93886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133437_ok]
  decide +kernel
def t93885 : CertTree := (.advance 0 3 t133436)
theorem t93885_ok : checkTreeNode 11 72 10 [2,1,7,0,4,0,9,6,0,5] [] [] t93885 = true := by
  dsimp only [t93885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133436_ok]
  decide +kernel
def t93884 : CertTree := (.advance 0 3 t133435)
theorem t93884_ok : checkTreeNode 11 72 10 [2,1,7,0,4,9,0,6,0,5] [] [] t93884 = true := by
  dsimp only [t93884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133435_ok]
  decide +kernel
def t93883 : CertTree := (.dual 10000 [(147,p 0x54a4a0aa2418a1cc40c61863083182),(1029,p 0xa9494154473143188),(736,p 0xa9494113463143188)] [])
theorem t93883_ok : checkTreeNode 11 72 10 [2,1,7,9,4,0,0,6,0,5] [] [] t93883 = true := by
  decide +kernel
def t93882 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t93882_ok : checkTreeNode 11 72 10 [2,1,7,0,4,0,0,6,0,5] [9] [] t93882 = true := by
  decide +kernel
def t57290 : CertTree := (.branch false t94243 [(2,t94244),(4,t94245),(6,t94246)])
theorem t57290_ok : checkTreeNode 11 72 9 [2,1,0,6,0,4,0,8,7,5] [] [] t57290 = true := by
  dsimp only [t57290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94243_ok,t94244_ok,t94245_ok,t94246_ok]
  decide +kernel
def t57289 : CertTree := (.conflictDup 5 7 8 10)
theorem t57289_ok : checkTreeNode 11 72 9 [2,1,0,6,0,4,8,0,7,5] [] [] t57289 = true := by
  decide +kernel
def t57288 : CertTree := (.conflictDup 4 6 8 10)
theorem t57288_ok : checkTreeNode 11 72 9 [2,1,0,6,8,4,0,0,7,5] [] [] t57288 = true := by
  decide +kernel
def t57287 : CertTree := (.dual 1 [(1,p 0x44739c294a)] [])
theorem t57287_ok : checkTreeNode 11 72 9 [2,1,8,6,0,4,0,0,7,5] [] [] t57287 = true := by
  decide +kernel
def t57286 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t57286_ok : checkTreeNode 11 72 9 [2,1,0,6,0,4,0,0,7,5] [8] [] t57286 = true := by
  decide +kernel
def t57285 : CertTree := (.branch false t94239 [(2,t94240),(4,t94241),(6,t94242)])
theorem t57285_ok : checkTreeNode 11 72 9 [2,1,0,6,0,4,0,7,8,5] [] [] t57285 = true := by
  dsimp only [t57285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94239_ok,t94240_ok,t94241_ok,t94242_ok]
  decide +kernel
def t57284 : CertTree := (.branch false t94235 [(2,t94236),(4,t94237),(8,t94238)])
theorem t57284_ok : checkTreeNode 11 72 9 [2,1,0,6,0,4,8,7,0,5] [] [] t57284 = true := by
  dsimp only [t57284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94235_ok,t94236_ok,t94237_ok,t94238_ok]
  decide +kernel
def t57283 : CertTree := (.branch false t94231 [(2,t94232),(6,t94233),(8,t94234)])
theorem t57283_ok : checkTreeNode 11 72 9 [2,1,0,6,8,4,0,7,0,5] [] [] t57283 = true := by
  dsimp only [t57283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94231_ok,t94232_ok,t94233_ok,t94234_ok]
  decide +kernel
def t57282 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t57282_ok : checkTreeNode 11 72 9 [2,1,8,6,0,4,0,7,0,5] [] [] t57282 = true := by
  decide +kernel
def t57281 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t57281_ok : checkTreeNode 11 72 9 [2,1,0,6,0,4,0,7,0,5] [8] [] t57281 = true := by
  decide +kernel
def t57280 : CertTree := (.branch false t94227 [(2,t94228),(4,t94229),(7,t94230)])
theorem t57280_ok : checkTreeNode 11 72 9 [2,1,0,6,0,4,7,0,8,5] [] [] t57280 = true := by
  dsimp only [t57280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94227_ok,t94228_ok,t94229_ok,t94230_ok]
  decide +kernel
def t57279 : CertTree := (.branch false t94223 [(2,t94224),(4,t94225),(8,t94226)])
theorem t57279_ok : checkTreeNode 11 72 9 [2,1,0,6,0,4,7,8,0,5] [] [] t57279 = true := by
  dsimp only [t57279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94223_ok,t94224_ok,t94225_ok,t94226_ok]
  decide +kernel
def t57278 : CertTree := (.branch false t94219 [(2,t94220),(7,t94221),(8,t94222)])
theorem t57278_ok : checkTreeNode 11 72 9 [2,1,0,6,8,4,7,0,0,5] [] [] t57278 = true := by
  dsimp only [t57278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94219_ok,t94220_ok,t94221_ok,t94222_ok]
  decide +kernel
def t57277 : CertTree := (.conflictDup 0 3 5 7)
theorem t57277_ok : checkTreeNode 11 72 9 [2,1,8,6,0,4,7,0,0,5] [] [] t57277 = true := by
  decide +kernel
def t57276 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t57276_ok : checkTreeNode 11 72 9 [2,1,0,6,0,4,7,0,0,5] [8] [] t57276 = true := by
  decide +kernel
def t57275 : CertTree := (.conflictDup 3 5 8 10)
theorem t57275_ok : checkTreeNode 11 72 9 [2,1,0,6,7,4,0,0,8,5] [] [] t57275 = true := by
  decide +kernel
def t57274 : CertTree := (.branch false t94215 [(2,t94216),(6,t94217),(8,t94218)])
theorem t57274_ok : checkTreeNode 11 72 9 [2,1,0,6,7,4,0,8,0,5] [] [] t57274 = true := by
  dsimp only [t57274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94215_ok,t94216_ok,t94217_ok,t94218_ok]
  decide +kernel
def t57273 : CertTree := (.branch false t94211 [(2,t94212),(7,t94213),(8,t94214)])
theorem t57273_ok : checkTreeNode 11 72 9 [2,1,0,6,7,4,8,0,0,5] [] [] t57273 = true := by
  dsimp only [t57273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94211_ok,t94212_ok,t94213_ok,t94214_ok]
  decide +kernel
def t57272 : CertTree := (.conflictDup 0 3 4 6)
theorem t57272_ok : checkTreeNode 11 72 9 [2,1,8,6,7,4,0,0,0,5] [] [] t57272 = true := by
  decide +kernel
def t57271 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t57271_ok : checkTreeNode 11 72 9 [2,1,0,6,7,4,0,0,0,5] [8] [] t57271 = true := by
  decide +kernel
def t56984 : CertTree := (.branch false t93944 [(2,t93945),(3,t93946),(5,t93947)])
theorem t56984_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,8,7,6,5] [] [] t56984 = true := by
  dsimp only [t56984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93944_ok,t93945_ok,t93946_ok,t93947_ok]
  decide +kernel
def t56983 : CertTree := (.branch false t93940 [(2,t93941),(3,t93942),(6,t93943)])
theorem t56983_ok : checkTreeNode 11 72 9 [2,1,0,0,4,8,0,7,6,5] [] [] t56983 = true := by
  dsimp only [t56983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93940_ok,t93941_ok,t93942_ok,t93943_ok]
  decide +kernel
def t56982 : CertTree := (.branch false t93936 [(2,t93937),(5,t93938),(6,t93939)])
theorem t56982_ok : checkTreeNode 11 72 9 [2,1,0,8,4,0,0,7,6,5] [] [] t56982 = true := by
  dsimp only [t56982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93936_ok,t93937_ok,t93938_ok,t93939_ok]
  decide +kernel
def t56981 : CertTree := (.conflictDup 0 3 8 10)
theorem t56981_ok : checkTreeNode 11 72 9 [2,1,8,0,4,0,0,7,6,5] [] [] t56981 = true := by
  decide +kernel
def t56980 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t56980_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,0,7,6,5] [8] [] t56980 = true := by
  decide +kernel
def t56979 : CertTree := (.branch false t93932 [(2,t93933),(3,t93934),(5,t93935)])
theorem t56979_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,7,8,6,5] [] [] t56979 = true := by
  dsimp only [t56979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93932_ok,t93933_ok,t93934_ok,t93935_ok]
  decide +kernel
def t56978 : CertTree := (.branch false t93928 [(2,t93929),(3,t93930),(7,t93931)])
theorem t56978_ok : checkTreeNode 11 72 9 [2,1,0,0,4,8,7,0,6,5] [] [] t56978 = true := by
  dsimp only [t56978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93928_ok,t93929_ok,t93930_ok,t93931_ok]
  decide +kernel
def t56977 : CertTree := (.branch false t93924 [(2,t93925),(5,t93926),(7,t93927)])
theorem t56977_ok : checkTreeNode 11 72 9 [2,1,0,8,4,0,7,0,6,5] [] [] t56977 = true := by
  dsimp only [t56977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93924_ok,t93925_ok,t93926_ok,t93927_ok]
  decide +kernel
def t56976 : CertTree := (.conflictDup 0 3 8 10)
theorem t56976_ok : checkTreeNode 11 72 9 [2,1,8,0,4,0,7,0,6,5] [] [] t56976 = true := by
  decide +kernel
def t56975 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t56975_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,7,0,6,5] [8] [] t56975 = true := by
  decide +kernel
def t56974 : CertTree := (.branch false t93920 [(2,t93921),(3,t93922),(5,t93923)])
theorem t56974_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,8,6,7,5] [] [] t56974 = true := by
  dsimp only [t56974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93920_ok,t93921_ok,t93922_ok,t93923_ok]
  decide +kernel
def t56973 : CertTree := (.conflictDup 4 6 8 10)
theorem t56973_ok : checkTreeNode 11 72 9 [2,1,0,0,4,8,0,6,7,5] [] [] t56973 = true := by
  decide +kernel
def t56972 : CertTree := (.conflictDup 3 5 8 10)
theorem t56972_ok : checkTreeNode 11 72 9 [2,1,0,8,4,0,0,6,7,5] [] [] t56972 = true := by
  decide +kernel
def t56971 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t56971_ok : checkTreeNode 11 72 9 [2,1,8,0,4,0,0,6,7,5] [] [] t56971 = true := by
  decide +kernel
def t56970 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t56970_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,0,6,7,5] [8] [] t56970 = true := by
  decide +kernel
def t56969 : CertTree := (.conflictDup 6 8 8 10)
theorem t56969_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,7,6,8,5] [] [] t56969 = true := by
  decide +kernel
def t56968 : CertTree := (.branch false t93916 [(2,t93917),(3,t93918),(8,t93919)])
theorem t56968_ok : checkTreeNode 11 72 9 [2,1,0,0,4,8,7,6,0,5] [] [] t56968 = true := by
  dsimp only [t56968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93916_ok,t93917_ok,t93918_ok,t93919_ok]
  decide +kernel
def t56967 : CertTree := (.branch false t93912 [(2,t93913),(5,t93914),(8,t93915)])
theorem t56967_ok : checkTreeNode 11 72 9 [2,1,0,8,4,0,7,6,0,5] [] [] t56967 = true := by
  dsimp only [t56967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93912_ok,t93913_ok,t93914_ok,t93915_ok]
  decide +kernel
def t56966 : CertTree := (.advance 1 3 t93911)
theorem t56966_ok : checkTreeNode 11 72 9 [2,1,8,0,4,0,7,6,0,5] [] [] t56966 = true := by
  dsimp only [t56966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93911_ok]
  decide +kernel
def t56965 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t56965_ok : checkTreeNode 11 72 9 [2,1,0,0,4,0,7,6,0,5] [8] [] t56965 = true := by
  decide +kernel
def t56964 : CertTree := (.branch false t93907 [(2,t93908),(3,t93909),(6,t93910)])
theorem t56964_ok : checkTreeNode 11 72 9 [2,1,0,0,4,7,0,6,8,5] [] [] t56964 = true := by
  dsimp only [t56964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93907_ok,t93908_ok,t93909_ok,t93910_ok]
  decide +kernel
def t56963 : CertTree := (.branch false t93903 [(2,t93904),(3,t93905),(8,t93906)])
theorem t56963_ok : checkTreeNode 11 72 9 [2,1,0,0,4,7,8,6,0,5] [] [] t56963 = true := by
  dsimp only [t56963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93903_ok,t93904_ok,t93905_ok,t93906_ok]
  decide +kernel
def t56962 : CertTree := (.branch false t93899 [(2,t93900),(6,t93901),(8,t93902)])
theorem t56962_ok : checkTreeNode 11 72 9 [2,1,0,8,4,7,0,6,0,5] [] [] t56962 = true := by
  dsimp only [t56962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93899_ok,t93900_ok,t93901_ok,t93902_ok]
  decide +kernel
def t56961 : CertTree := (.conflictDup 0 3 4 6)
theorem t56961_ok : checkTreeNode 11 72 9 [2,1,8,0,4,7,0,6,0,5] [] [] t56961 = true := by
  decide +kernel
def t56960 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t56960_ok : checkTreeNode 11 72 9 [2,1,0,0,4,7,0,6,0,5] [8] [] t56960 = true := by
  decide +kernel
def t56959 : CertTree := (.branch false t93895 [(2,t93896),(5,t93897),(6,t93898)])
theorem t56959_ok : checkTreeNode 11 72 9 [2,1,0,7,4,0,0,6,8,5] [] [] t56959 = true := by
  dsimp only [t56959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93895_ok,t93896_ok,t93897_ok,t93898_ok]
  decide +kernel
def t56958 : CertTree := (.branch false t93891 [(2,t93892),(5,t93893),(8,t93894)])
theorem t56958_ok : checkTreeNode 11 72 9 [2,1,0,7,4,0,8,6,0,5] [] [] t56958 = true := by
  dsimp only [t56958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93891_ok,t93892_ok,t93893_ok,t93894_ok]
  decide +kernel
def t56957 : CertTree := (.branch false t93887 [(2,t93888),(6,t93889),(8,t93890)])
theorem t56957_ok : checkTreeNode 11 72 9 [2,1,0,7,4,8,0,6,0,5] [] [] t56957 = true := by
  dsimp only [t56957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93887_ok,t93888_ok,t93889_ok,t93890_ok]
  decide +kernel
def t56956 : CertTree := (.conflictDup 0 3 3 5)
theorem t56956_ok : checkTreeNode 11 72 9 [2,1,8,7,4,0,0,6,0,5] [] [] t56956 = true := by
  decide +kernel
def t56955 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t56955_ok : checkTreeNode 11 72 9 [2,1,0,7,4,0,0,6,0,5] [8] [] t56955 = true := by
  decide +kernel
def t56954 : CertTree := (.branch false t93882 [(3,t93883),(5,t93884),(6,t93885),(8,t93886)])
theorem t56954_ok : checkTreeNode 11 72 9 [2,1,7,0,4,0,0,6,0,5] [] [] t56954 = true := by
  dsimp only [t56954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t93882_ok,t93883_ok,t93884_ok,t93885_ok,t93886_ok]
  decide +kernel
def t29411 : CertTree := (.branch false t57286 [(2,t57287),(4,t57288),(6,t57289),(7,t57290)])
theorem t29411_ok : checkTreeNode 11 72 8 [2,1,0,6,0,4,0,0,7,5] [] [] t29411 = true := by
  dsimp only [t29411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57286_ok,t57287_ok,t57288_ok,t57289_ok,t57290_ok]
  decide +kernel
def t29410 : CertTree := (.branch false t57281 [(2,t57282),(4,t57283),(6,t57284),(8,t57285)])
theorem t29410_ok : checkTreeNode 11 72 8 [2,1,0,6,0,4,0,7,0,5] [] [] t29410 = true := by
  dsimp only [t29410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57281_ok,t57282_ok,t57283_ok,t57284_ok,t57285_ok]
  decide +kernel
def t29409 : CertTree := (.branch false t57276 [(2,t57277),(4,t57278),(7,t57279),(8,t57280)])
theorem t29409_ok : checkTreeNode 11 72 8 [2,1,0,6,0,4,7,0,0,5] [] [] t29409 = true := by
  dsimp only [t29409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57276_ok,t57277_ok,t57278_ok,t57279_ok,t57280_ok]
  decide +kernel
def t29408 : CertTree := (.branch false t57271 [(2,t57272),(6,t57273),(7,t57274),(8,t57275)])
theorem t29408_ok : checkTreeNode 11 72 8 [2,1,0,6,7,4,0,0,0,5] [] [] t29408 = true := by
  dsimp only [t29408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57271_ok,t57272_ok,t57273_ok,t57274_ok,t57275_ok]
  decide +kernel
def t29407 : CertTree := (.dual 2 [(1,p 0x5513c7398314a)] [])
theorem t29407_ok : checkTreeNode 11 72 8 [2,1,7,6,0,4,0,0,0,5] [] [] t29407 = true := by
  decide +kernel
def t29406 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t29406_ok : checkTreeNode 11 72 8 [2,1,0,6,0,4,0,0,0,5] [7] [] t29406 = true := by
  decide +kernel
def t29279 : CertTree := (.branch false t56980 [(2,t56981),(3,t56982),(5,t56983),(6,t56984)])
theorem t29279_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,0,7,6,5] [] [] t29279 = true := by
  dsimp only [t29279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56980_ok,t56981_ok,t56982_ok,t56983_ok,t56984_ok]
  decide +kernel
def t29278 : CertTree := (.branch false t56975 [(2,t56976),(3,t56977),(5,t56978),(7,t56979)])
theorem t29278_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,7,0,6,5] [] [] t29278 = true := by
  dsimp only [t29278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56975_ok,t56976_ok,t56977_ok,t56978_ok,t56979_ok]
  decide +kernel
def t29277 : CertTree := (.conflictDup 4 6 8 10)
theorem t29277_ok : checkTreeNode 11 72 8 [2,1,0,0,4,7,0,0,6,5] [] [] t29277 = true := by
  decide +kernel
def t29276 : CertTree := (.conflictDup 3 5 8 10)
theorem t29276_ok : checkTreeNode 11 72 8 [2,1,0,7,4,0,0,0,6,5] [] [] t29276 = true := by
  decide +kernel
def t29275 : CertTree := (.dual 1 [(1,p 0x113c63182108)] [])
theorem t29275_ok : checkTreeNode 11 72 8 [2,1,7,0,4,0,0,0,6,5] [] [] t29275 = true := by
  decide +kernel
def t29274 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t29274_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,0,0,6,5] [7] [] t29274 = true := by
  decide +kernel
def t29273 : CertTree := (.branch false t56970 [(2,t56971),(3,t56972),(5,t56973),(6,t56974)])
theorem t29273_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,0,6,7,5] [] [] t29273 = true := by
  dsimp only [t29273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56970_ok,t56971_ok,t56972_ok,t56973_ok,t56974_ok]
  decide +kernel
def t29272 : CertTree := (.branch false t56965 [(2,t56966),(3,t56967),(5,t56968),(8,t56969)])
theorem t29272_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,7,6,0,5] [] [] t29272 = true := by
  dsimp only [t29272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56965_ok,t56966_ok,t56967_ok,t56968_ok,t56969_ok]
  decide +kernel
def t29271 : CertTree := (.branch false t56960 [(2,t56961),(3,t56962),(6,t56963),(8,t56964)])
theorem t29271_ok : checkTreeNode 11 72 8 [2,1,0,0,4,7,0,6,0,5] [] [] t29271 = true := by
  dsimp only [t29271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56960_ok,t56961_ok,t56962_ok,t56963_ok,t56964_ok]
  decide +kernel
def t29270 : CertTree := (.branch false t56955 [(2,t56956),(5,t56957),(6,t56958),(8,t56959)])
theorem t29270_ok : checkTreeNode 11 72 8 [2,1,0,7,4,0,0,6,0,5] [] [] t29270 = true := by
  dsimp only [t29270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56955_ok,t56956_ok,t56957_ok,t56958_ok,t56959_ok]
  decide +kernel
def t29269 : CertTree := (.advance 1 3 t56954)
theorem t29269_ok : checkTreeNode 11 72 8 [2,1,7,0,4,0,0,6,0,5] [] [] t29269 = true := by
  dsimp only [t29269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t56954_ok]
  decide +kernel
def t29268 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f34518828c2),(2,p 0x1529282a88e628d2c418820c2),(2,p 0x1529281e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t29268_ok : checkTreeNode 11 72 8 [2,1,0,0,4,0,0,6,0,5] [7] [] t29268 = true := by
  decide +kernel
def t12209 : CertTree := (.branch false t29406 [(2,t29407),(4,t29408),(6,t29409),(7,t29410),(8,t29411)])
theorem t12209_ok : checkTreeNode 11 72 7 [2,1,0,6,0,4,0,0,0,5] [] [] t12209 = true := by
  dsimp only [t12209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29406_ok,t29407_ok,t29408_ok,t29409_ok,t29410_ok,t29411_ok]
  decide +kernel
def t12208 : CertTree := (.dual 1 [(1,p 0x4d11ce7162108)] [])
theorem t12208_ok : checkTreeNode 11 72 7 [2,1,6,0,0,4,0,0,0,5] [] [] t12208 = true := by
  decide +kernel
def t12207 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44f34518828c2),(2,p 0x2aaaa41cc3cd2c418820c2),(2,p 0x2aa9e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t12207_ok : checkTreeNode 11 72 7 [2,1,0,0,0,4,0,0,0,5] [6] [] t12207 = true := by
  decide +kernel
def t12171 : CertTree := (.branch false t29274 [(2,t29275),(3,t29276),(5,t29277),(6,t29278),(7,t29279)])
theorem t12171_ok : checkTreeNode 11 72 7 [2,1,0,0,4,0,0,0,6,5] [] [] t12171 = true := by
  dsimp only [t12171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29274_ok,t29275_ok,t29276_ok,t29277_ok,t29278_ok,t29279_ok]
  decide +kernel
def t12170 : CertTree := (.branch false t29268 [(2,t29269),(3,t29270),(5,t29271),(6,t29272),(8,t29273)])
theorem t12170_ok : checkTreeNode 11 72 7 [2,1,0,0,4,0,0,6,0,5] [] [] t12170 = true := by
  dsimp only [t12170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29268_ok,t29269_ok,t29270_ok,t29271_ok,t29272_ok,t29273_ok]
  decide +kernel
end Pure11L72
