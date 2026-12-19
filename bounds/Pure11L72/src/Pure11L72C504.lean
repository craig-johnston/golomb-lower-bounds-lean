import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230611 : CertTree := (.conflictDup 0 3 6 9)
theorem t230611_ok : checkTreeNode 11 72 21 [1,5,20,4,9,3,11,7,8,2] [19] [] t230611 = true := by
  decide +kernel
def t230610 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230610_ok : checkTreeNode 11 72 21 [1,5,0,4,9,3,11,7,8,2] [20,19] [] t230610 = true := by
  decide +kernel
def t230588 : CertTree := (.conflictDup 1 4 6 10)
theorem t230588_ok : checkTreeNode 11 72 20 [1,5,19,4,9,3,11,7,8,2] [] [] t230588 = true := by
  decide +kernel
def t230587 : CertTree := (.branch false t230610 [(2,t230611)])
theorem t230587_ok : checkTreeNode 11 72 20 [1,5,0,4,9,3,11,7,8,2] [19] [] t230587 = true := by
  dsimp only [t230587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230610_ok,t230611_ok]
  decide +kernel
def t230459 : CertTree := (.conflictDup 2 5 6 9)
theorem t230459_ok : checkTreeNode 11 72 19 [1,5,18,4,8,3,13,10,7,2] [14] [] t230459 = true := by
  decide +kernel
def t230458 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t230458_ok : checkTreeNode 11 72 19 [1,5,0,4,8,3,13,10,7,2] [18,14] [] t230458 = true := by
  decide +kernel
def t230457 : CertTree := (.branch false t230587 [(2,t230588)])
theorem t230457_ok : checkTreeNode 11 72 19 [1,5,0,4,9,3,11,7,8,2] [] [] t230457 = true := by
  dsimp only [t230457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230587_ok,t230588_ok]
  decide +kernel
def t230095 : CertTree := (.branch false t230458 [(2,t230459)])
theorem t230095_ok : checkTreeNode 11 72 18 [1,5,0,4,8,3,13,10,7,2] [14] [] t230095 = true := by
  dsimp only [t230095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230458_ok,t230459_ok]
  decide +kernel
def t230094 : CertTree := (.conflictDup 2 5 7 10)
theorem t230094_ok : checkTreeNode 11 72 18 [1,5,14,4,8,3,10,17,7,2] [16] [] t230094 = true := by
  decide +kernel
def t230093 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t230093_ok : checkTreeNode 11 72 18 [1,5,14,4,8,3,10,0,7,2] [17,16] [] t230093 = true := by
  decide +kernel
def t230092 : CertTree := (.advance 6 8 t230457)
theorem t230092_ok : checkTreeNode 11 72 18 [1,5,0,4,9,3,11,7,8,2] [] [] t230092 = true := by
  dsimp only [t230092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230457_ok]
  decide +kernel
def t229234 : CertTree := (.conflictDup 0 3 7 9)
theorem t229234_ok : checkTreeNode 11 72 17 [1,5,16,4,10,3,8,15,7,2] [12] [] t229234 = true := by
  decide +kernel
def t229233 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229233_ok : checkTreeNode 11 72 17 [1,5,0,4,10,3,8,15,7,2] [16,12] [] t229233 = true := by
  decide +kernel
def t229232 : CertTree := (.advance 7 9 t230095)
theorem t229232_ok : checkTreeNode 11 72 17 [1,5,0,4,8,3,13,10,7,2] [14] [] t229232 = true := by
  dsimp only [t229232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230095_ok]
  decide +kernel
def t229231 : CertTree := (.conflictDup 3 7 7 10)
theorem t229231_ok : checkTreeNode 11 72 17 [1,5,14,4,8,3,10,16,7,2] [] [] t229231 = true := by
  decide +kernel
def t229230 : CertTree := (.branch false t230093 [(7,t230094)])
theorem t229230_ok : checkTreeNode 11 72 17 [1,5,14,4,8,3,10,0,7,2] [16] [] t229230 = true := by
  dsimp only [t229230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230093_ok,t230094_ok]
  decide +kernel
def t229229 : CertTree := (.conflictDup 1 3 7 10)
theorem t229229_ok : checkTreeNode 11 72 17 [1,5,16,4,11,3,10,12,7,2] [8] [] t229229 = true := by
  decide +kernel
def t229228 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229228_ok : checkTreeNode 11 72 17 [1,5,0,4,11,3,10,12,7,2] [16,8] [] t229228 = true := by
  decide +kernel
def t229227 : CertTree := (.conflictDup 2 4 7 10)
theorem t229227_ok : checkTreeNode 11 72 17 [1,5,16,4,10,3,12,11,7,2] [8] [] t229227 = true := by
  decide +kernel
def t229226 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229226_ok : checkTreeNode 11 72 17 [1,5,0,4,10,3,12,11,7,2] [16,8] [] t229226 = true := by
  decide +kernel
def t229225 : CertTree := (.advance 7 10 t230092)
theorem t229225_ok : checkTreeNode 11 72 17 [1,5,0,4,9,3,11,7,8,2] [] [] t229225 = true := by
  dsimp only [t229225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230092_ok]
  decide +kernel
def t229224 : CertTree := (.conflictDup 4 7 7 10)
theorem t229224_ok : checkTreeNode 11 72 17 [1,5,8,4,16,3,7,15,9,2] [] [] t229224 = true := by
  decide +kernel
def t229223 : CertTree := (.dual 2 [(2,p 0x294a)] [])
theorem t229223_ok : checkTreeNode 11 72 17 [1,5,8,4,0,3,7,15,9,2] [16] [] t229223 = true := by
  decide +kernel
def t229222 : CertTree := (.conflictDup 3 5 7 10)
theorem t229222_ok : checkTreeNode 11 72 17 [1,8,4,6,16,3,11,15,5,2] [] [] t229222 = true := by
  decide +kernel
def t229221 : CertTree := (.dual 1 [] [])
theorem t229221_ok : checkTreeNode 11 72 17 [1,8,4,6,0,3,11,15,5,2] [16] [] t229221 = true := by
  decide +kernel
def t227153 : CertTree := (.branch false t229233 [(2,t229234)])
theorem t227153_ok : checkTreeNode 11 72 16 [1,5,0,4,10,3,8,15,7,2] [12] [] t227153 = true := by
  dsimp only [t227153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229233_ok,t229234_ok]
  decide +kernel
def t227152 : CertTree := (.conflictDup 0 3 4 7)
theorem t227152_ok : checkTreeNode 11 72 16 [1,5,15,4,10,3,8,0,7,2] [12] [] t227152 = true := by
  decide +kernel
def t227151 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t227151_ok : checkTreeNode 11 72 16 [1,5,0,4,10,3,8,0,7,2] [15,12] [] t227151 = true := by
  decide +kernel
def t227150 : CertTree := (.advance 5 7 t229232)
theorem t227150_ok : checkTreeNode 11 72 16 [1,5,0,4,8,3,13,10,7,2] [14] [] t227150 = true := by
  dsimp only [t227150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229232_ok]
  decide +kernel
def t227149 : CertTree := (.branch false t229230 [(7,t229231)])
theorem t227149_ok : checkTreeNode 11 72 16 [1,5,14,4,8,3,10,0,7,2] [] [] t227149 = true := by
  dsimp only [t227149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229230_ok,t229231_ok]
  decide +kernel
def t227148 : CertTree := (.branch false t229228 [(2,t229229)])
theorem t227148_ok : checkTreeNode 11 72 16 [1,5,0,4,11,3,10,12,7,2] [8] [] t227148 = true := by
  dsimp only [t227148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229228_ok,t229229_ok]
  decide +kernel
def t227147 : CertTree := (.branch false t229226 [(2,t229227)])
theorem t227147_ok : checkTreeNode 11 72 16 [1,5,0,4,10,3,12,11,7,2] [8] [] t227147 = true := by
  dsimp only [t227147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229226_ok,t229227_ok]
  decide +kernel
def t227146 : CertTree := (.advance 3 6 t229225)
theorem t227146_ok : checkTreeNode 11 72 16 [1,5,0,4,9,3,11,7,8,2] [] [] t227146 = true := by
  dsimp only [t227146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229225_ok]
  decide +kernel
def t227145 : CertTree := (.branch false t229223 [(4,t229224)])
theorem t227145_ok : checkTreeNode 11 72 16 [1,5,8,4,0,3,7,15,9,2] [] [] t227145 = true := by
  dsimp only [t227145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229223_ok,t229224_ok]
  decide +kernel
def t227144 : CertTree := (.conflictDup 0 4 4 6)
theorem t227144_ok : checkTreeNode 11 72 16 [1,5,8,4,15,3,7,0,9,2] [] [] t227144 = true := by
  decide +kernel
def t227143 : CertTree := (.dual 5 [(1,p 0x2a420e21061e3148)] [])
theorem t227143_ok : checkTreeNode 11 72 16 [1,5,8,4,0,3,7,0,9,2] [15] [] t227143 = true := by
  decide +kernel
def t227142 : CertTree := (.branch false t229221 [(4,t229222)])
theorem t227142_ok : checkTreeNode 11 72 16 [1,8,4,6,0,3,11,15,5,2] [] [] t227142 = true := by
  dsimp only [t227142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229221_ok,t229222_ok]
  decide +kernel
def t227141 : CertTree := (.conflictDup 1 4 4 6)
theorem t227141_ok : checkTreeNode 11 72 16 [1,8,4,6,15,3,11,0,5,2] [] [] t227141 = true := by
  decide +kernel
def t227140 : CertTree := (.dual 1 [(1,p 0x4210)] [])
theorem t227140_ok : checkTreeNode 11 72 16 [1,8,4,6,0,3,11,0,5,2] [15] [] t227140 = true := by
  decide +kernel
def t223235 : CertTree := (.branch false t227151 [(2,t227152),(7,t227153)])
theorem t223235_ok : checkTreeNode 11 72 15 [1,5,0,4,10,3,8,0,7,2] [12] [] t223235 = true := by
  dsimp only [t223235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227151_ok,t227152_ok,t227153_ok]
  decide +kernel
def t223234 : CertTree := (.conflictDup 0 3 7 9)
theorem t223234_ok : checkTreeNode 11 72 15 [1,5,14,4,12,3,8,13,7,2] [10] [] t223234 = true := by
  decide +kernel
def t223233 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223233_ok : checkTreeNode 11 72 15 [1,5,0,4,12,3,8,13,7,2] [14,10] [] t223233 = true := by
  decide +kernel
def t223232 : CertTree := (.conflictDup 1 3 7 10)
theorem t223232_ok : checkTreeNode 11 72 15 [1,5,14,4,8,3,13,10,7,2] [] [] t223232 = true := by
  decide +kernel
def t223231 : CertTree := (.advance 3 6 t227150)
theorem t223231_ok : checkTreeNode 11 72 15 [1,5,0,4,8,3,13,10,7,2] [14] [] t223231 = true := by
  dsimp only [t223231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227150_ok]
  decide +kernel
def t223230 : CertTree := (.conflictDup 5 7 7 9)
theorem t223230_ok : checkTreeNode 11 72 15 [1,5,0,4,8,3,14,10,7,2] [13] [] t223230 = true := by
  decide +kernel
def t223229 : CertTree := (.conflictDup 1 3 7 10)
theorem t223229_ok : checkTreeNode 11 72 15 [1,5,14,4,8,3,0,10,7,2] [13] [] t223229 = true := by
  decide +kernel
def t223228 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t223228_ok : checkTreeNode 11 72 15 [1,5,0,4,8,3,0,10,7,2] [14,13] [] t223228 = true := by
  decide +kernel
def t223227 : CertTree := (.conflictDup 4 7 7 9)
theorem t223227_ok : checkTreeNode 11 72 15 [1,5,0,4,8,3,10,14,7,2] [] [] t223227 = true := by
  decide +kernel
def t223226 : CertTree := (.advance 3 6 t227149)
theorem t223226_ok : checkTreeNode 11 72 15 [1,5,14,4,8,3,10,0,7,2] [] [] t223226 = true := by
  dsimp only [t223226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227149_ok]
  decide +kernel
def t223225 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t223225_ok : checkTreeNode 11 72 15 [1,5,0,4,8,3,10,0,7,2] [14] [] t223225 = true := by
  decide +kernel
def t223224 : CertTree := (.conflictDup 0 3 7 10)
theorem t223224_ok : checkTreeNode 11 72 15 [1,5,14,4,12,3,10,11,7,2] [8] [] t223224 = true := by
  decide +kernel
def t223223 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223223_ok : checkTreeNode 11 72 15 [1,5,0,4,12,3,10,11,7,2] [14,8] [] t223223 = true := by
  decide +kernel
def t223222 : CertTree := (.advance 3 5 t227148)
theorem t223222_ok : checkTreeNode 11 72 15 [1,5,0,4,11,3,10,12,7,2] [8] [] t223222 = true := by
  dsimp only [t223222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227148_ok]
  decide +kernel
def t223221 : CertTree := (.advance 5 7 t227147)
theorem t223221_ok : checkTreeNode 11 72 15 [1,5,0,4,10,3,12,11,7,2] [8] [] t223221 = true := by
  dsimp only [t223221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227147_ok]
  decide +kernel
def t223220 : CertTree := (.advance 7 9 t227146)
theorem t223220_ok : checkTreeNode 11 72 15 [1,5,0,4,9,3,11,7,8,2] [] [] t223220 = true := by
  dsimp only [t223220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227146_ok]
  decide +kernel
def t223219 : CertTree := (.conflictDup 5 7 7 10)
theorem t223219_ok : checkTreeNode 11 72 15 [1,5,0,4,9,3,14,7,8,2] [11] [] t223219 = true := by
  decide +kernel
def t223218 : CertTree := (.dual 4 [(1,p 0x2241cc)] [])
theorem t223218_ok : checkTreeNode 11 72 15 [1,5,14,4,9,3,0,7,8,2] [11] [] t223218 = true := by
  decide +kernel
def t223217 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t223217_ok : checkTreeNode 11 72 15 [1,5,0,4,9,3,0,7,8,2] [14,11] [] t223217 = true := by
  decide +kernel
def t223216 : CertTree := (.branch false t227143 [(4,t227144),(7,t227145)])
theorem t223216_ok : checkTreeNode 11 72 15 [1,5,8,4,0,3,7,0,9,2] [] [] t223216 = true := by
  dsimp only [t223216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227143_ok,t227144_ok,t227145_ok]
  decide +kernel
def t223215 : CertTree := (.branch false t227140 [(4,t227141),(7,t227142)])
theorem t223215_ok : checkTreeNode 11 72 15 [1,8,4,6,0,3,11,0,5,2] [] [] t223215 = true := by
  dsimp only [t223215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227140_ok,t227141_ok,t227142_ok]
  decide +kernel
def t213963 : CertTree := (.advance 3 5 t223235)
theorem t213963_ok : checkTreeNode 11 72 14 [1,5,0,4,10,3,8,0,7,2] [12] [] t213963 = true := by
  dsimp only [t213963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223235_ok]
  decide +kernel
def t213962 : CertTree := (.branch false t223233 [(2,t223234)])
theorem t213962_ok : checkTreeNode 11 72 14 [1,5,0,4,12,3,8,13,7,2] [10] [] t213962 = true := by
  dsimp only [t213962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223233_ok,t223234_ok]
  decide +kernel
def t213961 : CertTree := (.conflictDup 0 4 4 7)
theorem t213961_ok : checkTreeNode 11 72 14 [1,5,13,4,12,3,8,0,7,2] [10] [] t213961 = true := by
  decide +kernel
def t213960 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213960_ok : checkTreeNode 11 72 14 [1,5,0,4,12,3,8,0,7,2] [13,10] [] t213960 = true := by
  decide +kernel
def t213959 : CertTree := (.branch false t223231 [(2,t223232)])
theorem t213959_ok : checkTreeNode 11 72 14 [1,5,0,4,8,3,13,10,7,2] [] [] t213959 = true := by
  dsimp only [t213959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223231_ok,t223232_ok]
  decide +kernel
def t213958 : CertTree := (.conflictDup 0 3 7 10)
theorem t213958_ok : checkTreeNode 11 72 14 [1,5,13,4,8,3,0,10,7,2] [] [] t213958 = true := by
  decide +kernel
def t213957 : CertTree := (.branch false t223228 [(2,t223229),(6,t223230)])
theorem t213957_ok : checkTreeNode 11 72 14 [1,5,0,4,8,3,0,10,7,2] [13] [] t213957 = true := by
  dsimp only [t213957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223228_ok,t223229_ok,t223230_ok]
  decide +kernel
def t213956 : CertTree := (.branch false t223225 [(2,t223226),(7,t223227)])
theorem t213956_ok : checkTreeNode 11 72 14 [1,5,0,4,8,3,10,0,7,2] [] [] t213956 = true := by
  dsimp only [t213956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223225_ok,t223226_ok,t223227_ok]
  decide +kernel
def t213955 : CertTree := (.branch false t223223 [(2,t223224)])
theorem t213955_ok : checkTreeNode 11 72 14 [1,5,0,4,12,3,10,11,7,2] [8] [] t213955 = true := by
  dsimp only [t213955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223223_ok,t223224_ok]
  decide +kernel
def t213954 : CertTree := (.advance 4 6 t223222)
theorem t213954_ok : checkTreeNode 11 72 14 [1,5,0,4,11,3,10,12,7,2] [8] [] t213954 = true := by
  dsimp only [t213954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223222_ok]
  decide +kernel
def t213953 : CertTree := (.advance 3 5 t223221)
theorem t213953_ok : checkTreeNode 11 72 14 [1,5,0,4,10,3,12,11,7,2] [8] [] t213953 = true := by
  dsimp only [t213953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223221_ok]
  decide +kernel
def t213952 : CertTree := (.advance 5 7 t223220)
theorem t213952_ok : checkTreeNode 11 72 14 [1,5,0,4,9,3,11,7,8,2] [] [] t213952 = true := by
  dsimp only [t213952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223220_ok]
  decide +kernel
def t213951 : CertTree := (.branch false t223217 [(2,t223218),(6,t223219)])
theorem t213951_ok : checkTreeNode 11 72 14 [1,5,0,4,9,3,0,7,8,2] [11] [] t213951 = true := by
  dsimp only [t213951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223217_ok,t223218_ok,t223219_ok]
  decide +kernel
def t213950 : CertTree := (.conflictDup 3 6 8 10)
theorem t213950_ok : checkTreeNode 11 72 14 [1,5,0,4,8,3,7,9,13,2] [] [] t213950 = true := by
  decide +kernel
def t213949 : CertTree := (.conflictDup 0 3 5 8)
theorem t213949_ok : checkTreeNode 11 72 14 [1,5,13,4,8,3,7,9,0,2] [] [] t213949 = true := by
  decide +kernel
def t213948 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t213948_ok : checkTreeNode 11 72 14 [1,5,0,4,8,3,7,9,0,2] [13] [] t213948 = true := by
  decide +kernel
def t213947 : CertTree := (.advance 0 3 t223216)
theorem t213947_ok : checkTreeNode 11 72 14 [1,5,8,4,0,3,7,0,9,2] [] [] t213947 = true := by
  dsimp only [t213947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223216_ok]
  decide +kernel
def t213946 : CertTree := (.conflictDup 3 7 7 10)
theorem t213946_ok : checkTreeNode 11 72 14 [1,5,0,4,7,3,9,8,13,2] [] [] t213946 = true := by
  decide +kernel
def t213945 : CertTree := (.conflictDup 2 4 6 8)
theorem t213945_ok : checkTreeNode 11 72 14 [1,5,13,4,7,3,9,8,0,2] [] [] t213945 = true := by
  decide +kernel
def t213944 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t213944_ok : checkTreeNode 11 72 14 [1,5,0,4,7,3,9,8,0,2] [13] [] t213944 = true := by
  decide +kernel
def t213943 : CertTree := (.conflictDup 1 4 5 8)
theorem t213943_ok : checkTreeNode 11 72 14 [1,10,4,8,0,3,6,13,5,2] [] [] t213943 = true := by
  decide +kernel
def t213942 : CertTree := (.conflictDup 1 4 4 7)
theorem t213942_ok : checkTreeNode 11 72 14 [1,10,4,8,13,3,6,0,5,2] [] [] t213942 = true := by
  decide +kernel
def t213941 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t213941_ok : checkTreeNode 11 72 14 [1,10,4,8,0,3,6,0,5,2] [13] [] t213941 = true := by
  decide +kernel
def t213940 : CertTree := (.conflictDup 4 7 7 10)
theorem t213940_ok : checkTreeNode 11 72 14 [1,0,4,6,9,3,8,13,5,2] [] [] t213940 = true := by
  decide +kernel
def t213939 : CertTree := (.conflictDup 0 3 3 6)
theorem t213939_ok : checkTreeNode 11 72 14 [1,13,4,6,9,3,8,0,5,2] [] [] t213939 = true := by
  decide +kernel
def t213938 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t213938_ok : checkTreeNode 11 72 14 [1,0,4,6,9,3,8,0,5,2] [13] [] t213938 = true := by
  decide +kernel
def t213937 : CertTree := (.conflictDup 4 7 7 10)
theorem t213937_ok : checkTreeNode 11 72 14 [1,0,4,6,8,3,9,13,5,2] [] [] t213937 = true := by
  decide +kernel
def t213936 : CertTree := (.conflictDup 1 3 3 6)
theorem t213936_ok : checkTreeNode 11 72 14 [1,13,4,6,8,3,9,0,5,2] [] [] t213936 = true := by
  decide +kernel
def t213935 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t213935_ok : checkTreeNode 11 72 14 [1,0,4,6,8,3,9,0,5,2] [13] [] t213935 = true := by
  decide +kernel
def t213934 : CertTree := (.advance 5 7 t223215)
theorem t213934_ok : checkTreeNode 11 72 14 [1,8,4,6,0,3,11,0,5,2] [] [] t213934 = true := by
  dsimp only [t213934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223215_ok]
  decide +kernel
def t195397 : CertTree := (.conflictDup 3 6 7 10)
theorem t195397_ok : checkTreeNode 11 72 13 [1,5,0,4,12,3,8,10,7,2] [] [] t195397 = true := by
  decide +kernel
def t195396 : CertTree := (.conflictDup 1 3 7 9)
theorem t195396_ok : checkTreeNode 11 72 13 [1,5,12,4,0,3,8,10,7,2] [] [] t195396 = true := by
  decide +kernel
def t195395 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t195395_ok : checkTreeNode 11 72 13 [1,5,0,4,0,3,8,10,7,2] [12] [] t195395 = true := by
  decide +kernel
def t195394 : CertTree := (.conflictDup 4 7 7 10)
theorem t195394_ok : checkTreeNode 11 72 13 [1,5,0,4,10,3,8,12,7,2] [] [] t195394 = true := by
  decide +kernel
def t195393 : CertTree := (.conflictDup 1 4 4 7)
theorem t195393_ok : checkTreeNode 11 72 13 [1,5,12,4,10,3,8,0,7,2] [] [] t195393 = true := by
  decide +kernel
def t195392 : CertTree := (.advance 4 6 t213963)
theorem t195392_ok : checkTreeNode 11 72 13 [1,5,0,4,10,3,8,0,7,2] [12] [] t195392 = true := by
  dsimp only [t195392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213963_ok]
  decide +kernel
def t195391 : CertTree := (.conflictDup 1 4 7 9)
theorem t195391_ok : checkTreeNode 11 72 13 [1,5,10,4,0,3,8,12,7,2] [] [] t195391 = true := by
  decide +kernel
def t195390 : CertTree := (.conflictDup 1 3 4 6)
theorem t195390_ok : checkTreeNode 11 72 13 [1,5,10,4,12,3,8,0,7,2] [] [] t195390 = true := by
  decide +kernel
def t195389 : CertTree := (.dual 5 [(1,p 0x2a420e21061e3148)] [])
theorem t195389_ok : checkTreeNode 11 72 13 [1,5,10,4,0,3,8,0,7,2] [12] [] t195389 = true := by
  decide +kernel
def t195388 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t195388_ok : checkTreeNode 11 72 13 [1,5,0,4,0,3,8,12,7,2] [10] [] t195388 = true := by
  decide +kernel
def t195387 : CertTree := (.branch false t213960 [(2,t213961),(7,t213962)])
theorem t195387_ok : checkTreeNode 11 72 13 [1,5,0,4,12,3,8,0,7,2] [10] [] t195387 = true := by
  dsimp only [t195387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213960_ok,t213961_ok,t213962_ok]
  decide +kernel
def t195386 : CertTree := (.dual 5 [(1,p 0x2a420e21061e3148)] [])
theorem t195386_ok : checkTreeNode 11 72 13 [1,5,12,4,0,3,8,0,7,2] [10] [] t195386 = true := by
  decide +kernel
def t195385 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t195385_ok : checkTreeNode 11 72 13 [1,5,0,4,0,3,8,0,7,2] [12,10] [] t195385 = true := by
  decide +kernel
def t195384 : CertTree := (.branch false t213957 [(2,t213958),(6,t213959)])
theorem t195384_ok : checkTreeNode 11 72 13 [1,5,0,4,8,3,0,10,7,2] [] [] t195384 = true := by
  dsimp only [t195384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213957_ok,t213958_ok,t213959_ok]
  decide +kernel
def t195383 : CertTree := (.advance 5 7 t213956)
theorem t195383_ok : checkTreeNode 11 72 13 [1,5,0,4,8,3,10,0,7,2] [] [] t195383 = true := by
  dsimp only [t195383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213956_ok]
  decide +kernel
def t195382 : CertTree := (.conflictDup 3 6 7 10)
theorem t195382_ok : checkTreeNode 11 72 13 [1,5,0,4,12,3,11,10,7,2] [8] [] t195382 = true := by
  decide +kernel
def t195381 : CertTree := (.conflictDup 1 3 7 9)
theorem t195381_ok : checkTreeNode 11 72 13 [1,5,12,4,0,3,11,10,7,2] [8] [] t195381 = true := by
  decide +kernel
def t195380 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195380_ok : checkTreeNode 11 72 13 [1,5,0,4,0,3,11,10,7,2] [12,8] [] t195380 = true := by
  decide +kernel
def t195379 : CertTree := (.conflictDup 3 5 5 7)
theorem t195379_ok : checkTreeNode 11 72 13 [1,5,0,4,11,3,12,10,7,2] [8] [] t195379 = true := by
  decide +kernel
def t195378 : CertTree := (.conflictDup 1 3 7 9)
theorem t195378_ok : checkTreeNode 11 72 13 [1,5,12,4,11,3,0,10,7,2] [8] [] t195378 = true := by
  decide +kernel
def t195377 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t195377_ok : checkTreeNode 11 72 13 [1,5,0,4,11,3,0,10,7,2] [12,8] [] t195377 = true := by
  decide +kernel
def t195376 : CertTree := (.advance 5 7 t213955)
theorem t195376_ok : checkTreeNode 11 72 13 [1,5,0,4,12,3,10,11,7,2] [8] [] t195376 = true := by
  dsimp only [t195376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213955_ok]
  decide +kernel
def t195375 : CertTree := (.conflictDup 0 3 7 9)
theorem t195375_ok : checkTreeNode 11 72 13 [1,5,12,4,0,3,10,11,7,2] [8] [] t195375 = true := by
  decide +kernel
def t195374 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t195374_ok : checkTreeNode 11 72 13 [1,5,0,4,0,3,10,11,7,2] [12,8] [] t195374 = true := by
  decide +kernel
def t195373 : CertTree := (.advance 5 7 t213954)
theorem t195373_ok : checkTreeNode 11 72 13 [1,5,0,4,11,3,10,12,7,2] [8] [] t195373 = true := by
  dsimp only [t195373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213954_ok]
  decide +kernel
def t195372 : CertTree := (.conflictDup 0 3 3 6)
theorem t195372_ok : checkTreeNode 11 72 13 [1,5,12,4,11,3,10,0,7,2] [8] [] t195372 = true := by
  decide +kernel
def t195371 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t195371_ok : checkTreeNode 11 72 13 [1,5,0,4,11,3,10,0,7,2] [12,8] [] t195371 = true := by
  decide +kernel
def t195370 : CertTree := (.advance 4 6 t213953)
theorem t195370_ok : checkTreeNode 11 72 13 [1,5,0,4,10,3,12,11,7,2] [8] [] t195370 = true := by
  dsimp only [t195370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213953_ok]
  decide +kernel
def t195369 : CertTree := (.conflictDup 0 3 7 9)
theorem t195369_ok : checkTreeNode 11 72 13 [1,5,12,4,10,3,0,11,7,2] [8] [] t195369 = true := by
  decide +kernel
def t195368 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t195368_ok : checkTreeNode 11 72 13 [1,5,0,4,10,3,0,11,7,2] [12,8] [] t195368 = true := by
  decide +kernel
def t195367 : CertTree := (.advance 3 5 t213952)
theorem t195367_ok : checkTreeNode 11 72 13 [1,5,0,4,9,3,11,7,8,2] [] [] t195367 = true := by
  dsimp only [t195367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213952_ok]
  decide +kernel
def t195366 : CertTree := (.advance 3 5 t213951)
theorem t195366_ok : checkTreeNode 11 72 13 [1,5,0,4,9,3,0,7,8,2] [11] [] t195366 = true := by
  dsimp only [t195366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213951_ok]
  decide +kernel
def t195365 : CertTree := (.conflictDup 3 6 7 10)
theorem t195365_ok : checkTreeNode 11 72 13 [1,5,0,4,12,3,7,8,9,2] [] [] t195365 = true := by
  decide +kernel
def t195364 : CertTree := (.conflictDup 1 3 7 9)
theorem t195364_ok : checkTreeNode 11 72 13 [1,5,12,4,0,3,7,8,9,2] [] [] t195364 = true := by
  decide +kernel
def t195363 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t195363_ok : checkTreeNode 11 72 13 [1,5,0,4,0,3,7,8,9,2] [12] [] t195363 = true := by
  decide +kernel
def t195362 : CertTree := (.branch false t213948 [(2,t213949),(8,t213950)])
theorem t195362_ok : checkTreeNode 11 72 13 [1,5,0,4,8,3,7,9,0,2] [] [] t195362 = true := by
  dsimp only [t195362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213948_ok,t213949_ok,t213950_ok]
  decide +kernel
def t195361 : CertTree := (.advance 1 3 t213947)
theorem t195361_ok : checkTreeNode 11 72 13 [1,5,8,4,0,3,7,0,9,2] [] [] t195361 = true := by
  dsimp only [t195361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213947_ok]
  decide +kernel
def t195360 : CertTree := (.branch false t213944 [(2,t213945),(8,t213946)])
theorem t195360_ok : checkTreeNode 11 72 13 [1,5,0,4,7,3,9,8,0,2] [] [] t195360 = true := by
  dsimp only [t195360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213944_ok,t213945_ok,t213946_ok]
  decide +kernel
def t195359 : CertTree := (.conflictDup 4 7 7 9)
theorem t195359_ok : checkTreeNode 11 72 13 [1,0,4,10,8,3,6,12,5,2] [] [] t195359 = true := by
  decide +kernel
def t195358 : CertTree := (.conflictDup 0 3 4 7)
theorem t195358_ok : checkTreeNode 11 72 13 [1,12,4,10,8,3,6,0,5,2] [] [] t195358 = true := by
  decide +kernel
def t195357 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t195357_ok : checkTreeNode 11 72 13 [1,0,4,10,8,3,6,0,5,2] [12] [] t195357 = true := by
  decide +kernel
def t195356 : CertTree := (.branch false t213941 [(4,t213942),(7,t213943)])
theorem t195356_ok : checkTreeNode 11 72 13 [1,10,4,8,0,3,6,0,5,2] [] [] t195356 = true := by
  dsimp only [t195356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213941_ok,t213942_ok,t213943_ok]
  decide +kernel
def t195355 : CertTree := (.conflictDup 3 6 7 10)
theorem t195355_ok : checkTreeNode 11 72 13 [1,0,4,10,6,3,8,12,5,2] [] [] t195355 = true := by
  decide +kernel
def t195354 : CertTree := (.conflictDup 0 3 4 7)
theorem t195354_ok : checkTreeNode 11 72 13 [1,12,4,10,6,3,8,0,5,2] [] [] t195354 = true := by
  decide +kernel
def t195353 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t195353_ok : checkTreeNode 11 72 13 [1,0,4,10,6,3,8,0,5,2] [12] [] t195353 = true := by
  decide +kernel
def t195352 : CertTree := (.conflictDup 2 5 6 9)
theorem t195352_ok : checkTreeNode 11 72 13 [1,0,4,6,12,3,8,9,5,2] [] [] t195352 = true := by
  decide +kernel
def t195351 : CertTree := (.conflictDup 1 3 7 10)
theorem t195351_ok : checkTreeNode 11 72 13 [1,12,4,6,0,3,8,9,5,2] [] [] t195351 = true := by
  decide +kernel
def t195350 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t195350_ok : checkTreeNode 11 72 13 [1,0,4,6,0,3,8,9,5,2] [12] [] t195350 = true := by
  decide +kernel
def t195349 : CertTree := (.branch false t213938 [(1,t213939),(7,t213940)])
theorem t195349_ok : checkTreeNode 11 72 13 [1,0,4,6,9,3,8,0,5,2] [] [] t195349 = true := by
  dsimp only [t195349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213938_ok,t213939_ok,t213940_ok]
  decide +kernel
def t195348 : CertTree := (.branch false t213935 [(1,t213936),(7,t213937)])
theorem t195348_ok : checkTreeNode 11 72 13 [1,0,4,6,8,3,9,0,5,2] [] [] t195348 = true := by
  dsimp only [t195348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213935_ok,t213936_ok,t213937_ok]
  decide +kernel
def t195347 : CertTree := (.advance 0 3 t213934)
theorem t195347_ok : checkTreeNode 11 72 13 [1,8,4,6,0,3,11,0,5,2] [] [] t195347 = true := by
  dsimp only [t195347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213934_ok]
  decide +kernel
def t166626 : CertTree := (.conflictDup 3 5 7 9)
theorem t166626_ok : checkTreeNode 11 72 12 [1,5,0,4,11,3,10,8,7,2] [] [] t166626 = true := by
  decide +kernel
def t166625 : CertTree := (.conflictDup 0 3 7 10)
theorem t166625_ok : checkTreeNode 11 72 12 [1,5,11,4,0,3,10,8,7,2] [] [] t166625 = true := by
  decide +kernel
def t166624 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(833,p 0x314a)] [])
theorem t166624_ok : checkTreeNode 11 72 12 [1,5,0,4,0,3,10,8,7,2] [11] [] t166624 = true := by
  decide +kernel
def t166623 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t166623_ok : checkTreeNode 11 72 12 [1,5,0,4,0,3,11,8,7,2] [10] [] t166623 = true := by
  decide +kernel
def t166622 : CertTree := (.conflictDup 3 5 7 9)
theorem t166622_ok : checkTreeNode 11 72 12 [1,5,0,4,11,3,0,8,7,2] [10] [] t166622 = true := by
  decide +kernel
def t166621 : CertTree := (.conflictDup 0 3 7 10)
theorem t166621_ok : checkTreeNode 11 72 12 [1,5,11,4,0,3,0,8,7,2] [10] [] t166621 = true := by
  decide +kernel
def t166620 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t166620_ok : checkTreeNode 11 72 12 [1,5,0,4,0,3,0,8,7,2] [11,10] [] t166620 = true := by
  decide +kernel
def t166619 : CertTree := (.branch false t195395 [(2,t195396),(4,t195397)])
theorem t166619_ok : checkTreeNode 11 72 12 [1,5,0,4,0,3,8,10,7,2] [] [] t166619 = true := by
  dsimp only [t166619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195395_ok,t195396_ok,t195397_ok]
  decide +kernel
def t166618 : CertTree := (.branch false t195392 [(2,t195393),(7,t195394)])
theorem t166618_ok : checkTreeNode 11 72 12 [1,5,0,4,10,3,8,0,7,2] [] [] t166618 = true := by
  dsimp only [t166618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195392_ok,t195393_ok,t195394_ok]
  decide +kernel
def t166617 : CertTree := (.branch false t195389 [(4,t195390),(7,t195391)])
theorem t166617_ok : checkTreeNode 11 72 12 [1,5,10,4,0,3,8,0,7,2] [] [] t166617 = true := by
  dsimp only [t166617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195389_ok,t195390_ok,t195391_ok]
  decide +kernel
def t166616 : CertTree := (.branch false t195385 [(2,t195386),(4,t195387),(7,t195388)])
theorem t166616_ok : checkTreeNode 11 72 12 [1,5,0,4,0,3,8,0,7,2] [10] [] t166616 = true := by
  dsimp only [t166616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195385_ok,t195386_ok,t195387_ok,t195388_ok]
  decide +kernel
def t166615 : CertTree := (.advance 3 5 t195384)
theorem t166615_ok : checkTreeNode 11 72 12 [1,5,0,4,8,3,0,10,7,2] [] [] t166615 = true := by
  dsimp only [t166615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195384_ok]
  decide +kernel
def t166614 : CertTree := (.advance 3 5 t195383)
theorem t166614_ok : checkTreeNode 11 72 12 [1,5,0,4,8,3,10,0,7,2] [] [] t166614 = true := by
  dsimp only [t166614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195383_ok]
  decide +kernel
def t166613 : CertTree := (.branch false t195380 [(2,t195381),(4,t195382)])
theorem t166613_ok : checkTreeNode 11 72 12 [1,5,0,4,0,3,11,10,7,2] [8] [] t166613 = true := by
  dsimp only [t166613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195380_ok,t195381_ok,t195382_ok]
  decide +kernel
def t166612 : CertTree := (.branch false t195377 [(2,t195378),(6,t195379)])
theorem t166612_ok : checkTreeNode 11 72 12 [1,5,0,4,11,3,0,10,7,2] [8] [] t166612 = true := by
  dsimp only [t166612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195377_ok,t195378_ok,t195379_ok]
  decide +kernel
def t166611 : CertTree := (.conflictDup 0 3 7 9)
theorem t166611_ok : checkTreeNode 11 72 12 [1,5,11,4,0,3,0,10,7,2] [8] [] t166611 = true := by
  decide +kernel
def t166610 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t166610_ok : checkTreeNode 11 72 12 [1,5,0,4,0,3,0,10,7,2] [11,8] [] t166610 = true := by
  decide +kernel
def t166609 : CertTree := (.branch false t195374 [(2,t195375),(4,t195376)])
theorem t166609_ok : checkTreeNode 11 72 12 [1,5,0,4,0,3,10,11,7,2] [8] [] t166609 = true := by
  dsimp only [t166609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195374_ok,t195375_ok,t195376_ok]
  decide +kernel
def t166608 : CertTree := (.branch false t195371 [(2,t195372),(7,t195373)])
theorem t166608_ok : checkTreeNode 11 72 12 [1,5,0,4,11,3,10,0,7,2] [8] [] t166608 = true := by
  dsimp only [t166608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195371_ok,t195372_ok,t195373_ok]
  decide +kernel
def t166607 : CertTree := (.dual 4 [(1,p 0x1521071a3148)] [])
theorem t166607_ok : checkTreeNode 11 72 12 [1,5,11,4,0,3,10,0,7,2] [8] [] t166607 = true := by
  decide +kernel
def t166606 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t166606_ok : checkTreeNode 11 72 12 [1,5,0,4,0,3,10,0,7,2] [11,8] [] t166606 = true := by
  decide +kernel
def t166605 : CertTree := (.branch false t195368 [(2,t195369),(6,t195370)])
theorem t166605_ok : checkTreeNode 11 72 12 [1,5,0,4,10,3,0,11,7,2] [8] [] t166605 = true := by
  dsimp only [t166605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195368_ok,t195369_ok,t195370_ok]
  decide +kernel
def t166604 : CertTree := (.conflictDup 3 5 5 7)
theorem t166604_ok : checkTreeNode 11 72 12 [1,5,0,4,10,3,11,0,7,2] [8] [] t166604 = true := by
  decide +kernel
def t166603 : CertTree := (.conflictDup 0 3 3 6)
theorem t166603_ok : checkTreeNode 11 72 12 [1,5,11,4,10,3,0,0,7,2] [8] [] t166603 = true := by
  decide +kernel
def t166602 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t166602_ok : checkTreeNode 11 72 12 [1,5,0,4,10,3,0,0,7,2] [11,8] [] t166602 = true := by
  decide +kernel
def t166601 : CertTree := (.conflictDup 3 5 7 9)
theorem t166601_ok : checkTreeNode 11 72 12 [1,5,0,4,11,3,9,7,8,2] [] [] t166601 = true := by
  decide +kernel
def t166600 : CertTree := (.conflictDup 0 3 7 10)
theorem t166600_ok : checkTreeNode 11 72 12 [1,5,11,4,0,3,9,7,8,2] [] [] t166600 = true := by
  decide +kernel
def t166599 : CertTree := (.dual 8 [(1,p 0x1e394834418820c2)] [])
theorem t166599_ok : checkTreeNode 11 72 12 [1,5,0,4,0,3,9,7,8,2] [11] [] t166599 = true := by
  decide +kernel
def t166598 : CertTree := (.advance 4 6 t195367)
theorem t166598_ok : checkTreeNode 11 72 12 [1,5,0,4,9,3,11,7,8,2] [] [] t166598 = true := by
  dsimp only [t166598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195367_ok]
  decide +kernel
def t166597 : CertTree := (.conflictDup 0 3 7 10)
theorem t166597_ok : checkTreeNode 11 72 12 [1,5,11,4,9,3,0,7,8,2] [] [] t166597 = true := by
  decide +kernel
def t166596 : CertTree := (.advance 4 6 t195366)
theorem t166596_ok : checkTreeNode 11 72 12 [1,5,0,4,9,3,0,7,8,2] [11] [] t166596 = true := by
  dsimp only [t166596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195366_ok]
  decide +kernel
def t166595 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(833,p 0x314a)] [])
theorem t166595_ok : checkTreeNode 11 72 12 [1,5,0,4,0,3,11,7,8,2] [9] [] t166595 = true := by
  decide +kernel
def t166594 : CertTree := (.conflictDup 3 5 7 9)
theorem t166594_ok : checkTreeNode 11 72 12 [1,5,0,4,11,3,0,7,8,2] [9] [] t166594 = true := by
  decide +kernel
def t166593 : CertTree := (.conflictDup 0 3 7 10)
theorem t166593_ok : checkTreeNode 11 72 12 [1,5,11,4,0,3,0,7,8,2] [9] [] t166593 = true := by
  decide +kernel
def t166592 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t166592_ok : checkTreeNode 11 72 12 [1,5,0,4,0,3,0,7,8,2] [11,9] [] t166592 = true := by
  decide +kernel
def t166591 : CertTree := (.branch false t195363 [(2,t195364),(4,t195365)])
theorem t166591_ok : checkTreeNode 11 72 12 [1,5,0,4,0,3,7,8,9,2] [] [] t166591 = true := by
  dsimp only [t166591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195363_ok,t195364_ok,t195365_ok]
  decide +kernel
def t166590 : CertTree := (.conflictDup 3 5 8 10)
theorem t166590_ok : checkTreeNode 11 72 12 [1,5,0,4,9,3,7,8,11,2] [] [] t166590 = true := by
  decide +kernel
def t166589 : CertTree := (.conflictDup 2 4 6 8)
theorem t166589_ok : checkTreeNode 11 72 12 [1,5,11,4,9,3,7,8,0,2] [] [] t166589 = true := by
  decide +kernel
def t166588 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t166588_ok : checkTreeNode 11 72 12 [1,5,0,4,9,3,7,8,0,2] [11] [] t166588 = true := by
  decide +kernel
def t166587 : CertTree := (.advance 3 5 t195362)
theorem t166587_ok : checkTreeNode 11 72 12 [1,5,0,4,8,3,7,9,0,2] [] [] t166587 = true := by
  dsimp only [t166587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195362_ok]
  decide +kernel
def t166586 : CertTree := (.advance 2 4 t195361)
theorem t166586_ok : checkTreeNode 11 72 12 [1,5,8,4,0,3,7,0,9,2] [] [] t166586 = true := by
  dsimp only [t166586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195361_ok]
  decide +kernel
def t166585 : CertTree := (.conflictDup 1 3 8 10)
theorem t166585_ok : checkTreeNode 11 72 12 [1,5,8,4,0,3,7,9,11,2] [] [] t166585 = true := by
  decide +kernel
def t166584 : CertTree := (.conflictDup 0 3 4 6)
theorem t166584_ok : checkTreeNode 11 72 12 [1,5,8,4,11,3,7,9,0,2] [] [] t166584 = true := by
  decide +kernel
def t166583 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t166583_ok : checkTreeNode 11 72 12 [1,5,8,4,0,3,7,9,0,2] [11] [] t166583 = true := by
  decide +kernel
def t166582 : CertTree := (.advance 5 7 t195360)
theorem t166582_ok : checkTreeNode 11 72 12 [1,5,0,4,7,3,9,8,0,2] [] [] t166582 = true := by
  dsimp only [t166582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195360_ok]
  decide +kernel
def t166581 : CertTree := (.branch false t195357 [(1,t195358),(7,t195359)])
theorem t166581_ok : checkTreeNode 11 72 12 [1,0,4,10,8,3,6,0,5,2] [] [] t166581 = true := by
  dsimp only [t166581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195357_ok,t195358_ok,t195359_ok]
  decide +kernel
def t166580 : CertTree := (.conflictDup 2 5 6 10)
theorem t166580_ok : checkTreeNode 11 72 12 [1,0,4,8,11,3,6,10,5,2] [] [] t166580 = true := by
  decide +kernel
def t166579 : CertTree := (.conflictDup 1 3 7 9)
theorem t166579_ok : checkTreeNode 11 72 12 [1,11,4,8,0,3,6,10,5,2] [] [] t166579 = true := by
  decide +kernel
def t166578 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t166578_ok : checkTreeNode 11 72 12 [1,0,4,8,0,3,6,10,5,2] [11] [] t166578 = true := by
  decide +kernel
def t166577 : CertTree := (.conflictDup 3 5 7 10)
theorem t166577_ok : checkTreeNode 11 72 12 [1,0,4,8,10,3,6,11,5,2] [] [] t166577 = true := by
  decide +kernel
def t166576 : CertTree := (.conflictDup 0 2 2 4)
theorem t166576_ok : checkTreeNode 11 72 12 [1,11,4,8,10,3,6,0,5,2] [] [] t166576 = true := by
  decide +kernel
def t166575 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t166575_ok : checkTreeNode 11 72 12 [1,0,4,8,10,3,6,0,5,2] [11] [] t166575 = true := by
  decide +kernel
def t166574 : CertTree := (.advance 2 4 t195356)
theorem t166574_ok : checkTreeNode 11 72 12 [1,10,4,8,0,3,6,0,5,2] [] [] t166574 = true := by
  dsimp only [t166574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195356_ok]
  decide +kernel
def t166573 : CertTree := (.conflictDup 3 6 6 8)
theorem t166573_ok : checkTreeNode 11 72 12 [1,0,4,10,6,3,11,8,5,2] [] [] t166573 = true := by
  decide +kernel
def t166572 : CertTree := (.conflictDup 1 3 7 10)
theorem t166572_ok : checkTreeNode 11 72 12 [1,11,4,10,6,3,0,8,5,2] [] [] t166572 = true := by
  decide +kernel
def t166571 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t166571_ok : checkTreeNode 11 72 12 [1,0,4,10,6,3,0,8,5,2] [11] [] t166571 = true := by
  decide +kernel
def t166570 : CertTree := (.branch false t195353 [(1,t195354),(7,t195355)])
theorem t166570_ok : checkTreeNode 11 72 12 [1,0,4,10,6,3,8,0,5,2] [] [] t166570 = true := by
  dsimp only [t166570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195353_ok,t195354_ok,t195355_ok]
  decide +kernel
def t166569 : CertTree := (.conflictDup 2 5 7 10)
theorem t166569_ok : checkTreeNode 11 72 12 [1,0,4,8,6,3,10,11,5,2] [] [] t166569 = true := by
  decide +kernel
def t166568 : CertTree := (.conflictDup 0 2 2 4)
theorem t166568_ok : checkTreeNode 11 72 12 [1,11,4,8,6,3,10,0,5,2] [] [] t166568 = true := by
  decide +kernel
def t166567 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t166567_ok : checkTreeNode 11 72 12 [1,0,4,8,6,3,10,0,5,2] [11] [] t166567 = true := by
  decide +kernel
def t166566 : CertTree := (.conflictDup 2 6 6 10)
theorem t166566_ok : checkTreeNode 11 72 12 [1,0,4,6,11,3,9,8,5,2] [] [] t166566 = true := by
  decide +kernel
def t166565 : CertTree := (.conflictDup 1 3 7 10)
theorem t166565_ok : checkTreeNode 11 72 12 [1,11,4,6,0,3,9,8,5,2] [] [] t166565 = true := by
  decide +kernel
def t166564 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t166564_ok : checkTreeNode 11 72 12 [1,0,4,6,0,3,9,8,5,2] [11] [] t166564 = true := by
  decide +kernel
def t166563 : CertTree := (.branch false t195350 [(1,t195351),(4,t195352)])
theorem t166563_ok : checkTreeNode 11 72 12 [1,0,4,6,0,3,8,9,5,2] [] [] t166563 = true := by
  dsimp only [t166563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195350_ok,t195351_ok,t195352_ok]
  decide +kernel
def t166562 : CertTree := (.advance 4 6 t195349)
theorem t166562_ok : checkTreeNode 11 72 12 [1,0,4,6,9,3,8,0,5,2] [] [] t166562 = true := by
  dsimp only [t166562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195349_ok]
  decide +kernel
def t166561 : CertTree := (.advance 5 7 t195348)
theorem t166561_ok : checkTreeNode 11 72 12 [1,0,4,6,8,3,9,0,5,2] [] [] t166561 = true := by
  dsimp only [t166561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195348_ok]
  decide +kernel
def t166560 : CertTree := (.conflictDup 1 4 7 10)
theorem t166560_ok : checkTreeNode 11 72 12 [1,8,4,6,0,3,0,11,5,2] [] [] t166560 = true := by
  decide +kernel
def t166559 : CertTree := (.advance 1 3 t195347)
theorem t166559_ok : checkTreeNode 11 72 12 [1,8,4,6,0,3,11,0,5,2] [] [] t166559 = true := by
  dsimp only [t166559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195347_ok]
  decide +kernel
def t166558 : CertTree := (.dual 5 [(1,p 0x153c739839ca),(1,p 0x89e39cc)] [])
theorem t166558_ok : checkTreeNode 11 72 12 [1,8,4,6,11,3,0,0,5,2] [] [] t166558 = true := by
  decide +kernel
def t166557 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t166557_ok : checkTreeNode 11 72 12 [1,8,4,6,0,3,0,0,5,2] [11] [] t166557 = true := by
  decide +kernel
def t130055 : CertTree := (.branch false t166624 [(2,t166625),(4,t166626)])
theorem t130055_ok : checkTreeNode 11 72 11 [1,5,0,4,0,3,10,8,7,2] [] [] t130055 = true := by
  dsimp only [t130055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166624_ok,t166625_ok,t166626_ok]
  decide +kernel
def t130054 : CertTree := (.conflictDup 3 6 7 10)
theorem t130054_ok : checkTreeNode 11 72 11 [1,5,0,4,10,3,0,8,7,2] [] [] t130054 = true := by
  decide +kernel
def t130053 : CertTree := (.conflictDup 1 3 7 9)
theorem t130053_ok : checkTreeNode 11 72 11 [1,5,10,4,0,3,0,8,7,2] [] [] t130053 = true := by
  decide +kernel
def t130052 : CertTree := (.branch false t166620 [(2,t166621),(4,t166622),(6,t166623)])
theorem t130052_ok : checkTreeNode 11 72 11 [1,5,0,4,0,3,0,8,7,2] [10] [] t130052 = true := by
  dsimp only [t130052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166620_ok,t166621_ok,t166622_ok,t166623_ok]
  decide +kernel
def t130051 : CertTree := (.advance 5 7 t166619)
theorem t130051_ok : checkTreeNode 11 72 11 [1,5,0,4,0,3,8,10,7,2] [] [] t130051 = true := by
  dsimp only [t130051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166619_ok]
  decide +kernel
def t130050 : CertTree := (.advance 5 7 t166618)
theorem t130050_ok : checkTreeNode 11 72 11 [1,5,0,4,10,3,8,0,7,2] [] [] t130050 = true := by
  dsimp only [t130050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166618_ok]
  decide +kernel
def t130049 : CertTree := (.advance 5 7 t166617)
theorem t130049_ok : checkTreeNode 11 72 11 [1,5,10,4,0,3,8,0,7,2] [] [] t130049 = true := by
  dsimp only [t130049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166617_ok]
  decide +kernel
def t130048 : CertTree := (.advance 5 7 t166616)
theorem t130048_ok : checkTreeNode 11 72 11 [1,5,0,4,0,3,8,0,7,2] [10] [] t130048 = true := by
  dsimp only [t130048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166616_ok]
  decide +kernel
def t130047 : CertTree := (.advance 4 6 t166615)
theorem t130047_ok : checkTreeNode 11 72 11 [1,5,0,4,8,3,0,10,7,2] [] [] t130047 = true := by
  dsimp only [t130047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166615_ok]
  decide +kernel
def t130046 : CertTree := (.advance 4 6 t166614)
theorem t130046_ok : checkTreeNode 11 72 11 [1,5,0,4,8,3,10,0,7,2] [] [] t130046 = true := by
  dsimp only [t130046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166614_ok]
  decide +kernel
def t130045 : CertTree := (.conflictDup 1 3 3 6)
theorem t130045_ok : checkTreeNode 11 72 11 [1,5,10,4,8,3,0,0,7,2] [] [] t130045 = true := by
  decide +kernel
def t130044 : CertTree := (.dual 10003 [(1429,p 0x1544739839ca2c418820c2),(4285,p 0x2239ce)] [])
theorem t130044_ok : checkTreeNode 11 72 11 [1,5,0,4,8,3,0,0,7,2] [10] [] t130044 = true := by
  decide +kernel
def t130043 : CertTree := (.conflictDup 1 4 7 9)
theorem t130043_ok : checkTreeNode 11 72 11 [1,5,8,4,0,3,0,10,7,2] [] [] t130043 = true := by
  decide +kernel
def t130042 : CertTree := (.conflictDup 1 3 5 7)
theorem t130042_ok : checkTreeNode 11 72 11 [1,5,8,4,0,3,10,0,7,2] [] [] t130042 = true := by
  decide +kernel
def t130041 : CertTree := (.conflictDup 1 3 4 6)
theorem t130041_ok : checkTreeNode 11 72 11 [1,5,8,4,10,3,0,0,7,2] [] [] t130041 = true := by
  decide +kernel
def t130040 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t130040_ok : checkTreeNode 11 72 11 [1,5,8,4,0,3,0,0,7,2] [10] [] t130040 = true := by
  decide +kernel
def t130039 : CertTree := (.branch false t166610 [(2,t166611),(4,t166612),(6,t166613)])
theorem t130039_ok : checkTreeNode 11 72 11 [1,5,0,4,0,3,0,10,7,2] [8] [] t130039 = true := by
  dsimp only [t130039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166610_ok,t166611_ok,t166612_ok,t166613_ok]
  decide +kernel
def t130038 : CertTree := (.branch false t166606 [(2,t166607),(4,t166608),(7,t166609)])
theorem t130038_ok : checkTreeNode 11 72 11 [1,5,0,4,0,3,10,0,7,2] [8] [] t130038 = true := by
  dsimp only [t130038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166606_ok,t166607_ok,t166608_ok,t166609_ok]
  decide +kernel
def t130037 : CertTree := (.branch false t166602 [(2,t166603),(6,t166604),(7,t166605)])
theorem t130037_ok : checkTreeNode 11 72 11 [1,5,0,4,10,3,0,0,7,2] [8] [] t130037 = true := by
  dsimp only [t130037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166602_ok,t166603_ok,t166604_ok,t166605_ok]
  decide +kernel
def t130036 : CertTree := (.dual 3 [(1,p 0x54f1ce61a2948)] [])
theorem t130036_ok : checkTreeNode 11 72 11 [1,5,10,4,0,3,0,0,7,2] [8] [] t130036 = true := by
  decide +kernel
def t130035 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t130035_ok : checkTreeNode 11 72 11 [1,5,0,4,0,3,0,0,7,2] [10,8] [] t130035 = true := by
  decide +kernel
def t130034 : CertTree := (.branch false t166599 [(2,t166600),(4,t166601)])
theorem t130034_ok : checkTreeNode 11 72 11 [1,5,0,4,0,3,9,7,8,2] [] [] t130034 = true := by
  dsimp only [t130034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166599_ok,t166600_ok,t166601_ok]
  decide +kernel
def t130033 : CertTree := (.branch false t166596 [(2,t166597),(6,t166598)])
theorem t130033_ok : checkTreeNode 11 72 11 [1,5,0,4,9,3,0,7,8,2] [] [] t130033 = true := by
  dsimp only [t130033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166596_ok,t166597_ok,t166598_ok]
  decide +kernel
def t130032 : CertTree := (.branch false t166592 [(2,t166593),(4,t166594),(6,t166595)])
theorem t130032_ok : checkTreeNode 11 72 11 [1,5,0,4,0,3,0,7,8,2] [9] [] t130032 = true := by
  dsimp only [t130032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166592_ok,t166593_ok,t166594_ok,t166595_ok]
  decide +kernel
def t130031 : CertTree := (.conflictDup 4 6 8 10)
theorem t130031_ok : checkTreeNode 11 72 11 [1,5,0,4,9,3,8,7,10,2] [] [] t130031 = true := by
  decide +kernel
def t130030 : CertTree := (.conflictDup 1 3 6 8)
theorem t130030_ok : checkTreeNode 11 72 11 [1,5,10,4,9,3,8,7,0,2] [] [] t130030 = true := by
  decide +kernel
def t130029 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t130029_ok : checkTreeNode 11 72 11 [1,5,0,4,9,3,8,7,0,2] [10] [] t130029 = true := by
  decide +kernel
def t130028 : CertTree := (.advance 8 10 t166591)
theorem t130028_ok : checkTreeNode 11 72 11 [1,5,0,4,0,3,7,8,9,2] [] [] t130028 = true := by
  dsimp only [t130028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166591_ok]
  decide +kernel
def t130027 : CertTree := (.branch false t166588 [(2,t166589),(8,t166590)])
theorem t130027_ok : checkTreeNode 11 72 11 [1,5,0,4,9,3,7,8,0,2] [] [] t130027 = true := by
  dsimp only [t130027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166588_ok,t166589_ok,t166590_ok]
  decide +kernel
def t130026 : CertTree := (.advance 4 6 t166587)
theorem t130026_ok : checkTreeNode 11 72 11 [1,5,0,4,8,3,7,9,0,2] [] [] t130026 = true := by
  dsimp only [t130026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166587_ok]
  decide +kernel
def t130025 : CertTree := (.advance 8 10 t166586)
theorem t130025_ok : checkTreeNode 11 72 11 [1,5,8,4,0,3,7,0,9,2] [] [] t130025 = true := by
  dsimp only [t130025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166586_ok]
  decide +kernel
def t130024 : CertTree := (.branch false t166583 [(4,t166584),(8,t166585)])
theorem t130024_ok : checkTreeNode 11 72 11 [1,5,8,4,0,3,7,9,0,2] [] [] t130024 = true := by
  dsimp only [t130024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166583_ok,t166584_ok,t166585_ok]
  decide +kernel
def t130023 : CertTree := (.advance 3 5 t166582)
theorem t130023_ok : checkTreeNode 11 72 11 [1,5,0,4,7,3,9,8,0,2] [] [] t130023 = true := by
  dsimp only [t130023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166582_ok]
  decide +kernel
def t130022 : CertTree := (.conflictDup 4 7 7 10)
theorem t130022_ok : checkTreeNode 11 72 11 [1,0,4,0,8,3,6,10,5,2] [] [] t130022 = true := by
  decide +kernel
def t130021 : CertTree := (.advance 4 6 t166581)
theorem t130021_ok : checkTreeNode 11 72 11 [1,0,4,10,8,3,6,0,5,2] [] [] t130021 = true := by
  dsimp only [t130021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166581_ok]
  decide +kernel
def t130020 : CertTree := (.conflictDup 0 2 4 6)
theorem t130020_ok : checkTreeNode 11 72 11 [1,10,4,0,8,3,6,0,5,2] [] [] t130020 = true := by
  decide +kernel
def t130019 : CertTree := (.dual 10000 [(714,p 0x2a520e290610828f1c83122082),(1429,p 0x890838910830e1882)] [])
theorem t130019_ok : checkTreeNode 11 72 11 [1,0,4,0,8,3,6,0,5,2] [10] [] t130019 = true := by
  decide +kernel
def t130018 : CertTree := (.branch false t166578 [(1,t166579),(4,t166580)])
theorem t130018_ok : checkTreeNode 11 72 11 [1,0,4,8,0,3,6,10,5,2] [] [] t130018 = true := by
  dsimp only [t130018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166578_ok,t166579_ok,t166580_ok]
  decide +kernel
def t130017 : CertTree := (.branch false t166575 [(1,t166576),(7,t166577)])
theorem t130017_ok : checkTreeNode 11 72 11 [1,0,4,8,10,3,6,0,5,2] [] [] t130017 = true := by
  dsimp only [t130017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166575_ok,t166576_ok,t166577_ok]
  decide +kernel
def t130016 : CertTree := (.advance 0 2 t166574)
theorem t130016_ok : checkTreeNode 11 72 11 [1,10,4,8,0,3,6,0,5,2] [] [] t130016 = true := by
  dsimp only [t130016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166574_ok]
  decide +kernel
def t130015 : CertTree := (.dual 10001 [(159,p 0x2a520e29061e39481ca31e3882),(952,p 0x2a520e29061e394818a3122082),(1111,p 0xa1082)] [])
theorem t130015_ok : checkTreeNode 11 72 11 [1,0,4,8,0,3,6,0,5,2] [10] [] t130015 = true := by
  decide +kernel
def t130014 : CertTree := (.conflictDup 5 7 7 9)
theorem t130014_ok : checkTreeNode 11 72 11 [1,0,4,0,6,3,10,8,5,2] [] [] t130014 = true := by
  decide +kernel
def t130013 : CertTree := (.branch false t166571 [(1,t166572),(6,t166573)])
theorem t130013_ok : checkTreeNode 11 72 11 [1,0,4,10,6,3,0,8,5,2] [] [] t130013 = true := by
  dsimp only [t130013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166571_ok,t166572_ok,t166573_ok]
  decide +kernel
def t130012 : CertTree := (.conflictDup 0 3 7 10)
theorem t130012_ok : checkTreeNode 11 72 11 [1,10,4,0,6,3,0,8,5,2] [] [] t130012 = true := by
  decide +kernel
def t130011 : CertTree := (.dual 10000 [(714,p 0x1528e610728d1883122082),(1429,p 0x78e730b10830e1882)] [])
theorem t130011_ok : checkTreeNode 11 72 11 [1,0,4,0,6,3,0,8,5,2] [10] [] t130011 = true := by
  decide +kernel
def t130010 : CertTree := (.conflictDup 4 7 7 10)
theorem t130010_ok : checkTreeNode 11 72 11 [1,0,4,0,6,3,8,10,5,2] [] [] t130010 = true := by
  decide +kernel
def t130009 : CertTree := (.advance 5 7 t166570)
theorem t130009_ok : checkTreeNode 11 72 11 [1,0,4,10,6,3,8,0,5,2] [] [] t130009 = true := by
  dsimp only [t130009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166570_ok]
  decide +kernel
def t130008 : CertTree := (.conflictDup 0 2 5 7)
theorem t130008_ok : checkTreeNode 11 72 11 [1,10,4,0,6,3,8,0,5,2] [] [] t130008 = true := by
  decide +kernel
def t130007 : CertTree := (.dual 10006 [(556,p 0x2a520e290614828f1c831a3082),(1111,p 0x521014840e1882)] [])
theorem t130007_ok : checkTreeNode 11 72 11 [1,0,4,0,6,3,8,0,5,2] [10] [] t130007 = true := by
  decide +kernel
def t130006 : CertTree := (.conflictDup 3 6 7 10)
theorem t130006_ok : checkTreeNode 11 72 11 [1,0,4,8,6,3,0,10,5,2] [] [] t130006 = true := by
  decide +kernel
def t130005 : CertTree := (.branch false t166567 [(1,t166568),(7,t166569)])
theorem t130005_ok : checkTreeNode 11 72 11 [1,0,4,8,6,3,10,0,5,2] [] [] t130005 = true := by
  dsimp only [t130005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166567_ok,t166568_ok,t166569_ok]
  decide +kernel
def t130004 : CertTree := (.conflictDup 1 3 3 5)
theorem t130004_ok : checkTreeNode 11 72 11 [1,10,4,8,6,3,0,0,5,2] [] [] t130004 = true := by
  decide +kernel
def t130003 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t130003_ok : checkTreeNode 11 72 11 [1,0,4,8,6,3,0,0,5,2] [10] [] t130003 = true := by
  decide +kernel
def t130002 : CertTree := (.branch false t166564 [(1,t166565),(4,t166566)])
theorem t130002_ok : checkTreeNode 11 72 11 [1,0,4,6,0,3,9,8,5,2] [] [] t130002 = true := by
  dsimp only [t130002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166564_ok,t166565_ok,t166566_ok]
  decide +kernel
def t130001 : CertTree := (.advance 5 7 t166563)
theorem t130001_ok : checkTreeNode 11 72 11 [1,0,4,6,0,3,8,9,5,2] [] [] t130001 = true := by
  dsimp only [t130001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166563_ok]
  decide +kernel
def t130000 : CertTree := (.advance 5 7 t166562)
theorem t130000_ok : checkTreeNode 11 72 11 [1,0,4,6,9,3,8,0,5,2] [] [] t130000 = true := by
  dsimp only [t130000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166562_ok]
  decide +kernel
def t129999 : CertTree := (.advance 4 6 t166561)
theorem t129999_ok : checkTreeNode 11 72 11 [1,0,4,6,8,3,9,0,5,2] [] [] t129999 = true := by
  dsimp only [t129999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166561_ok]
  decide +kernel
def t129998 : CertTree := (.branch false t166557 [(4,t166558),(6,t166559),(7,t166560)])
theorem t129998_ok : checkTreeNode 11 72 11 [1,8,4,6,0,3,0,0,5,2] [] [] t129998 = true := by
  dsimp only [t129998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166557_ok,t166558_ok,t166559_ok,t166560_ok]
  decide +kernel
def t90460 : CertTree := (.branch false t130052 [(2,t130053),(4,t130054),(6,t130055)])
theorem t90460_ok : checkTreeNode 11 72 10 [1,5,0,4,0,3,0,8,7,2] [] [] t90460 = true := by
  dsimp only [t90460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130052_ok,t130053_ok,t130054_ok,t130055_ok]
  decide +kernel
def t90459 : CertTree := (.branch false t130048 [(2,t130049),(4,t130050),(7,t130051)])
theorem t90459_ok : checkTreeNode 11 72 10 [1,5,0,4,0,3,8,0,7,2] [] [] t90459 = true := by
  dsimp only [t90459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130048_ok,t130049_ok,t130050_ok,t130051_ok]
  decide +kernel
def t90458 : CertTree := (.branch false t130044 [(2,t130045),(6,t130046),(7,t130047)])
theorem t90458_ok : checkTreeNode 11 72 10 [1,5,0,4,8,3,0,0,7,2] [] [] t90458 = true := by
  dsimp only [t90458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130044_ok,t130045_ok,t130046_ok,t130047_ok]
  decide +kernel
def t90457 : CertTree := (.branch false t130040 [(4,t130041),(6,t130042),(7,t130043)])
theorem t90457_ok : checkTreeNode 11 72 10 [1,5,8,4,0,3,0,0,7,2] [] [] t90457 = true := by
  dsimp only [t90457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130040_ok,t130041_ok,t130042_ok,t130043_ok]
  decide +kernel
def t90456 : CertTree := (.branch false t130035 [(2,t130036),(4,t130037),(6,t130038),(7,t130039)])
theorem t90456_ok : checkTreeNode 11 72 10 [1,5,0,4,0,3,0,0,7,2] [8] [] t90456 = true := by
  dsimp only [t90456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130035_ok,t130036_ok,t130037_ok,t130038_ok,t130039_ok]
  decide +kernel
def t90455 : CertTree := (.advance 8 10 t130034)
theorem t90455_ok : checkTreeNode 11 72 10 [1,5,0,4,0,3,9,7,8,2] [] [] t90455 = true := by
  dsimp only [t90455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130034_ok]
  decide +kernel
def t90454 : CertTree := (.advance 8 10 t130033)
theorem t90454_ok : checkTreeNode 11 72 10 [1,5,0,4,9,3,0,7,8,2] [] [] t90454 = true := by
  dsimp only [t90454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130033_ok]
  decide +kernel
def t90453 : CertTree := (.conflictDup 0 3 7 9)
theorem t90453_ok : checkTreeNode 11 72 10 [1,5,9,4,0,3,0,7,8,2] [] [] t90453 = true := by
  decide +kernel
def t90452 : CertTree := (.advance 8 10 t130032)
theorem t90452_ok : checkTreeNode 11 72 10 [1,5,0,4,0,3,0,7,8,2] [9] [] t90452 = true := by
  dsimp only [t90452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130032_ok]
  decide +kernel
def t90451 : CertTree := (.conflictDup 5 7 8 10)
theorem t90451_ok : checkTreeNode 11 72 10 [1,5,0,4,0,3,8,7,9,2] [] [] t90451 = true := by
  decide +kernel
def t90450 : CertTree := (.branch false t130029 [(2,t130030),(8,t130031)])
theorem t90450_ok : checkTreeNode 11 72 10 [1,5,0,4,9,3,8,7,0,2] [] [] t90450 = true := by
  dsimp only [t90450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130029_ok,t130030_ok,t130031_ok]
  decide +kernel
def t90449 : CertTree := (.conflictDup 0 3 6 8)
theorem t90449_ok : checkTreeNode 11 72 10 [1,5,9,4,0,3,8,7,0,2] [] [] t90449 = true := by
  decide +kernel
def t90448 : CertTree := (.dual 10004 [(179,p 0x54a4a0524e292622394834518828c2),(535,p 0x54a4a0524e29262239482c418820c2),(179,p 0x2a525029271e31482c418820c2),(536,p 0x2a525029271e314824418820c2)] [])
theorem t90448_ok : checkTreeNode 11 72 10 [1,5,0,4,0,3,8,7,0,2] [9] [] t90448 = true := by
  decide +kernel
def t90447 : CertTree := (.conflictDup 4 6 8 10)
theorem t90447_ok : checkTreeNode 11 72 10 [1,5,0,4,8,3,0,7,9,2] [] [] t90447 = true := by
  decide +kernel
def t90446 : CertTree := (.conflictDup 3 5 5 7)
theorem t90446_ok : checkTreeNode 11 72 10 [1,5,0,4,8,3,9,7,0,2] [] [] t90446 = true := by
  decide +kernel
def t90445 : CertTree := (.conflictDup 0 3 3 6)
theorem t90445_ok : checkTreeNode 11 72 10 [1,5,9,4,8,3,0,7,0,2] [] [] t90445 = true := by
  decide +kernel
def t90444 : CertTree := (.dual 9998 [(833,p 0x54a4a0a94730839441c834618830c2),(1667,p 0x5252)] [])
theorem t90444_ok : checkTreeNode 11 72 10 [1,5,0,4,8,3,0,7,0,2] [9] [] t90444 = true := by
  decide +kernel
def t90443 : CertTree := (.conflictDup 0 4 7 10)
theorem t90443_ok : checkTreeNode 11 72 10 [1,5,8,4,0,3,0,7,9,2] [] [] t90443 = true := by
  decide +kernel
def t90442 : CertTree := (.conflictDup 2 4 5 7)
theorem t90442_ok : checkTreeNode 11 72 10 [1,5,8,4,0,3,9,7,0,2] [] [] t90442 = true := by
  decide +kernel
def t90441 : CertTree := (.conflictDup 2 4 4 6)
theorem t90441_ok : checkTreeNode 11 72 10 [1,5,8,4,9,3,0,7,0,2] [] [] t90441 = true := by
  decide +kernel
def t90440 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t90440_ok : checkTreeNode 11 72 10 [1,5,8,4,0,3,0,7,0,2] [9] [] t90440 = true := by
  decide +kernel
def t90439 : CertTree := (.advance 5 7 t130028)
theorem t90439_ok : checkTreeNode 11 72 10 [1,5,0,4,0,3,7,8,9,2] [] [] t90439 = true := by
  dsimp only [t90439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130028_ok]
  decide +kernel
def t90438 : CertTree := (.advance 5 7 t130027)
theorem t90438_ok : checkTreeNode 11 72 10 [1,5,0,4,9,3,7,8,0,2] [] [] t90438 = true := by
  dsimp only [t90438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130027_ok]
  decide +kernel
def t90437 : CertTree := (.conflictDup 0 3 6 8)
theorem t90437_ok : checkTreeNode 11 72 10 [1,5,9,4,0,3,7,8,0,2] [] [] t90437 = true := by
  decide +kernel
def t90436 : CertTree := (.dual 10004 [(179,p 0x54a4a0524e292622394834518828c2),(535,p 0x54a4a0524e29262239482c418820c2),(179,p 0x2a525029271e31482c418820c2),(536,p 0x2a525029271e314824418820c2)] [])
theorem t90436_ok : checkTreeNode 11 72 10 [1,5,0,4,0,3,7,8,0,2] [9] [] t90436 = true := by
  decide +kernel
def t90435 : CertTree := (.conflictDup 4 6 8 10)
theorem t90435_ok : checkTreeNode 11 72 10 [1,5,0,4,8,3,7,0,9,2] [] [] t90435 = true := by
  decide +kernel
def t90434 : CertTree := (.advance 5 7 t130026)
theorem t90434_ok : checkTreeNode 11 72 10 [1,5,0,4,8,3,7,9,0,2] [] [] t90434 = true := by
  dsimp only [t90434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130026_ok]
  decide +kernel
def t90433 : CertTree := (.conflictDup 1 4 4 7)
theorem t90433_ok : checkTreeNode 11 72 10 [1,5,9,4,8,3,7,0,0,2] [] [] t90433 = true := by
  decide +kernel
def t90432 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t90432_ok : checkTreeNode 11 72 10 [1,5,0,4,8,3,7,0,0,2] [9] [] t90432 = true := by
  decide +kernel
def t90431 : CertTree := (.advance 5 7 t130025)
theorem t90431_ok : checkTreeNode 11 72 10 [1,5,8,4,0,3,7,0,9,2] [] [] t90431 = true := by
  dsimp only [t90431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130025_ok]
  decide +kernel
def t90430 : CertTree := (.advance 5 7 t130024)
theorem t90430_ok : checkTreeNode 11 72 10 [1,5,8,4,0,3,7,9,0,2] [] [] t90430 = true := by
  dsimp only [t90430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130024_ok]
  decide +kernel
def t90429 : CertTree := (.conflictDup 2 4 4 6)
theorem t90429_ok : checkTreeNode 11 72 10 [1,5,8,4,9,3,7,0,0,2] [] [] t90429 = true := by
  decide +kernel
def t90428 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t90428_ok : checkTreeNode 11 72 10 [1,5,8,4,0,3,7,0,0,2] [9] [] t90428 = true := by
  decide +kernel
def t90427 : CertTree := (.conflictDup 3 5 8 10)
theorem t90427_ok : checkTreeNode 11 72 10 [1,5,0,4,7,3,0,8,9,2] [] [] t90427 = true := by
  decide +kernel
def t90426 : CertTree := (.advance 4 6 t130023)
theorem t90426_ok : checkTreeNode 11 72 10 [1,5,0,4,7,3,9,8,0,2] [] [] t90426 = true := by
  dsimp only [t90426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130023_ok]
  decide +kernel
def t90425 : CertTree := (.conflictDup 1 3 3 6)
theorem t90425_ok : checkTreeNode 11 72 10 [1,5,9,4,7,3,0,8,0,2] [] [] t90425 = true := by
  decide +kernel
def t90424 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839439c834518828c2),(1,p 0xa4a439ce)] [])
theorem t90424_ok : checkTreeNode 11 72 10 [1,5,0,4,7,3,0,8,0,2] [9] [] t90424 = true := by
  decide +kernel
def t90423 : CertTree := (.conflictDup 0 4 7 9)
theorem t90423_ok : checkTreeNode 11 72 10 [1,5,7,4,0,3,0,9,8,2] [] [] t90423 = true := by
  decide +kernel
def t90422 : CertTree := (.conflictDup 1 3 5 7)
theorem t90422_ok : checkTreeNode 11 72 10 [1,5,7,4,0,3,9,0,8,2] [] [] t90422 = true := by
  decide +kernel
def t90421 : CertTree := (.conflictDup 1 3 4 6)
theorem t90421_ok : checkTreeNode 11 72 10 [1,5,7,4,9,3,0,0,8,2] [] [] t90421 = true := by
  decide +kernel
def t90420 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t90420_ok : checkTreeNode 11 72 10 [1,5,7,4,0,3,0,0,8,2] [9] [] t90420 = true := by
  decide +kernel
def t90419 : CertTree := (.conflictDup 2 4 8 10)
theorem t90419_ok : checkTreeNode 11 72 10 [1,5,7,4,0,3,0,8,9,2] [] [] t90419 = true := by
  decide +kernel
def t90418 : CertTree := (.conflictDup 0 4 6 8)
theorem t90418_ok : checkTreeNode 11 72 10 [1,5,7,4,0,3,9,8,0,2] [] [] t90418 = true := by
  decide +kernel
def t90417 : CertTree := (.conflictDup 1 3 4 6)
theorem t90417_ok : checkTreeNode 11 72 10 [1,5,7,4,9,3,0,8,0,2] [] [] t90417 = true := by
  decide +kernel
def t90416 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t90416_ok : checkTreeNode 11 72 10 [1,5,7,4,0,3,0,8,0,2] [9] [] t90416 = true := by
  decide +kernel
def t90415 : CertTree := (.conflictDup 2 4 5 7)
theorem t90415_ok : checkTreeNode 11 72 10 [1,0,4,8,0,3,9,6,5,2] [] [] t90415 = true := by
  decide +kernel
def t90414 : CertTree := (.conflictDup 2 4 4 6)
theorem t90414_ok : checkTreeNode 11 72 10 [1,0,4,8,9,3,0,6,5,2] [] [] t90414 = true := by
  decide +kernel
def t90413 : CertTree := (.conflictDup 1 3 7 10)
theorem t90413_ok : checkTreeNode 11 72 10 [1,9,4,8,0,3,0,6,5,2] [] [] t90413 = true := by
  decide +kernel
def t90412 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t90412_ok : checkTreeNode 11 72 10 [1,0,4,8,0,3,0,6,5,2] [9] [] t90412 = true := by
  decide +kernel
def t90411 : CertTree := (.branch false t130019 [(1,t130020),(3,t130021),(7,t130022)])
theorem t90411_ok : checkTreeNode 11 72 10 [1,0,4,0,8,3,6,0,5,2] [] [] t90411 = true := by
  dsimp only [t90411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130019_ok,t130020_ok,t130021_ok,t130022_ok]
  decide +kernel
def t90410 : CertTree := (.branch false t130015 [(1,t130016),(4,t130017),(7,t130018)])
theorem t90410_ok : checkTreeNode 11 72 10 [1,0,4,8,0,3,6,0,5,2] [] [] t90410 = true := by
  dsimp only [t90410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130015_ok,t130016_ok,t130017_ok,t130018_ok]
  decide +kernel
def t90409 : CertTree := (.branch false t130011 [(1,t130012),(3,t130013),(6,t130014)])
theorem t90409_ok : checkTreeNode 11 72 10 [1,0,4,0,6,3,0,8,5,2] [] [] t90409 = true := by
  dsimp only [t90409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130011_ok,t130012_ok,t130013_ok,t130014_ok]
  decide +kernel
def t90408 : CertTree := (.branch false t130007 [(1,t130008),(3,t130009),(7,t130010)])
theorem t90408_ok : checkTreeNode 11 72 10 [1,0,4,0,6,3,8,0,5,2] [] [] t90408 = true := by
  dsimp only [t90408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130007_ok,t130008_ok,t130009_ok,t130010_ok]
  decide +kernel
def t90407 : CertTree := (.branch false t130003 [(1,t130004),(6,t130005),(7,t130006)])
theorem t90407_ok : checkTreeNode 11 72 10 [1,0,4,8,6,3,0,0,5,2] [] [] t90407 = true := by
  dsimp only [t90407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130003_ok,t130004_ok,t130005_ok,t130006_ok]
  decide +kernel
def t90406 : CertTree := (.advance 2 4 t130002)
theorem t90406_ok : checkTreeNode 11 72 10 [1,0,4,6,0,3,9,8,5,2] [] [] t90406 = true := by
  dsimp only [t90406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130002_ok]
  decide +kernel
def t90405 : CertTree := (.conflictDup 3 5 7 10)
theorem t90405_ok : checkTreeNode 11 72 10 [1,0,4,6,9,3,0,8,5,2] [] [] t90405 = true := by
  decide +kernel
def t90404 : CertTree := (.conflictDup 1 3 7 9)
theorem t90404_ok : checkTreeNode 11 72 10 [1,9,4,6,0,3,0,8,5,2] [] [] t90404 = true := by
  decide +kernel
def t90403 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t90403_ok : checkTreeNode 11 72 10 [1,0,4,6,0,3,0,8,5,2] [9] [] t90403 = true := by
  decide +kernel
def t90402 : CertTree := (.advance 2 4 t130001)
theorem t90402_ok : checkTreeNode 11 72 10 [1,0,4,6,0,3,8,9,5,2] [] [] t90402 = true := by
  dsimp only [t90402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130001_ok]
  decide +kernel
def t90401 : CertTree := (.advance 2 4 t130000)
theorem t90401_ok : checkTreeNode 11 72 10 [1,0,4,6,9,3,8,0,5,2] [] [] t90401 = true := by
  dsimp only [t90401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130000_ok]
  decide +kernel
def t90400 : CertTree := (.conflictDup 0 2 2 4)
theorem t90400_ok : checkTreeNode 11 72 10 [1,9,4,6,0,3,8,0,5,2] [] [] t90400 = true := by
  decide +kernel
def t90399 : CertTree := (.dual 10000 [(385,p 0x2a520e25061e39481ca3162882),(1153,p 0x2a4a0e21061a314814a3122082)] [])
theorem t90399_ok : checkTreeNode 11 72 10 [1,0,4,6,0,3,8,0,5,2] [9] [] t90399 = true := by
  decide +kernel
def t90398 : CertTree := (.conflictDup 3 5 7 9)
theorem t90398_ok : checkTreeNode 11 72 10 [1,0,4,6,8,3,0,9,5,2] [] [] t90398 = true := by
  decide +kernel
def t90397 : CertTree := (.advance 2 4 t129999)
theorem t90397_ok : checkTreeNode 11 72 10 [1,0,4,6,8,3,9,0,5,2] [] [] t90397 = true := by
  dsimp only [t90397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129999_ok]
  decide +kernel
def t90396 : CertTree := (.conflictDup 0 3 3 5)
theorem t90396_ok : checkTreeNode 11 72 10 [1,9,4,6,8,3,0,0,5,2] [] [] t90396 = true := by
  decide +kernel
def t90395 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t90395_ok : checkTreeNode 11 72 10 [1,0,4,6,8,3,0,0,5,2] [9] [] t90395 = true := by
  decide +kernel
def t90394 : CertTree := (.advance 2 4 t129998)
theorem t90394_ok : checkTreeNode 11 72 10 [1,8,4,6,0,3,0,0,5,2] [] [] t90394 = true := by
  dsimp only [t90394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129998_ok]
  decide +kernel
def t54538 : CertTree := (.advance 8 10 t90460)
theorem t54538_ok : checkTreeNode 11 72 9 [1,5,0,4,0,3,0,8,7,2] [] [] t54538 = true := by
  dsimp only [t54538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90460_ok]
  decide +kernel
def t54537 : CertTree := (.advance 8 10 t90459)
theorem t54537_ok : checkTreeNode 11 72 9 [1,5,0,4,0,3,8,0,7,2] [] [] t54537 = true := by
  dsimp only [t54537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90459_ok]
  decide +kernel
def t54536 : CertTree := (.advance 8 10 t90458)
theorem t54536_ok : checkTreeNode 11 72 9 [1,5,0,4,8,3,0,0,7,2] [] [] t54536 = true := by
  dsimp only [t54536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90458_ok]
  decide +kernel
def t54535 : CertTree := (.advance 8 10 t90457)
theorem t54535_ok : checkTreeNode 11 72 9 [1,5,8,4,0,3,0,0,7,2] [] [] t54535 = true := by
  dsimp only [t54535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90457_ok]
  decide +kernel
def t54534 : CertTree := (.advance 8 10 t90456)
theorem t54534_ok : checkTreeNode 11 72 9 [1,5,0,4,0,3,0,0,7,2] [8] [] t54534 = true := by
  dsimp only [t54534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90456_ok]
  decide +kernel
def t54533 : CertTree := (.branch false t90452 [(2,t90453),(4,t90454),(6,t90455)])
theorem t54533_ok : checkTreeNode 11 72 9 [1,5,0,4,0,3,0,7,8,2] [] [] t54533 = true := by
  dsimp only [t54533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90452_ok,t90453_ok,t90454_ok,t90455_ok]
  decide +kernel
def t54532 : CertTree := (.branch false t90448 [(2,t90449),(4,t90450),(8,t90451)])
theorem t54532_ok : checkTreeNode 11 72 9 [1,5,0,4,0,3,8,7,0,2] [] [] t54532 = true := by
  dsimp only [t54532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90448_ok,t90449_ok,t90450_ok,t90451_ok]
  decide +kernel
def t54531 : CertTree := (.branch false t90444 [(2,t90445),(6,t90446),(8,t90447)])
theorem t54531_ok : checkTreeNode 11 72 9 [1,5,0,4,8,3,0,7,0,2] [] [] t54531 = true := by
  dsimp only [t54531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90444_ok,t90445_ok,t90446_ok,t90447_ok]
  decide +kernel
def t54530 : CertTree := (.branch false t90440 [(4,t90441),(6,t90442),(8,t90443)])
theorem t54530_ok : checkTreeNode 11 72 9 [1,5,8,4,0,3,0,7,0,2] [] [] t54530 = true := by
  dsimp only [t54530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90440_ok,t90441_ok,t90442_ok,t90443_ok]
  decide +kernel
def t54529 : CertTree := (.dual 4 [(1,p 0xa94941120e61a314824318818c2)] [])
theorem t54529_ok : checkTreeNode 11 72 9 [1,5,0,4,0,3,0,7,0,2] [8] [] t54529 = true := by
  decide +kernel
def t54528 : CertTree := (.conflictDup 5 7 8 10)
theorem t54528_ok : checkTreeNode 11 72 9 [1,5,0,4,0,3,7,0,8,2] [] [] t54528 = true := by
  decide +kernel
def t54527 : CertTree := (.branch false t90436 [(2,t90437),(4,t90438),(8,t90439)])
theorem t54527_ok : checkTreeNode 11 72 9 [1,5,0,4,0,3,7,8,0,2] [] [] t54527 = true := by
  dsimp only [t54527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90436_ok,t90437_ok,t90438_ok,t90439_ok]
  decide +kernel
def t54526 : CertTree := (.branch false t90432 [(2,t90433),(7,t90434),(8,t90435)])
theorem t54526_ok : checkTreeNode 11 72 9 [1,5,0,4,8,3,7,0,0,2] [] [] t54526 = true := by
  dsimp only [t54526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90432_ok,t90433_ok,t90434_ok,t90435_ok]
  decide +kernel
def t54525 : CertTree := (.branch false t90428 [(4,t90429),(7,t90430),(8,t90431)])
theorem t54525_ok : checkTreeNode 11 72 9 [1,5,8,4,0,3,7,0,0,2] [] [] t54525 = true := by
  dsimp only [t54525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90428_ok,t90429_ok,t90430_ok,t90431_ok]
  decide +kernel
def t54524 : CertTree := (.dual 6 [(1,p 0xaaa4a0e21061e394824418820c2)] [])
theorem t54524_ok : checkTreeNode 11 72 9 [1,5,0,4,0,3,7,0,0,2] [8] [] t54524 = true := by
  decide +kernel
def t54523 : CertTree := (.conflictDup 4 6 8 10)
theorem t54523_ok : checkTreeNode 11 72 9 [1,5,0,4,7,3,0,0,8,2] [] [] t54523 = true := by
  decide +kernel
def t54522 : CertTree := (.branch false t90424 [(2,t90425),(6,t90426),(8,t90427)])
theorem t54522_ok : checkTreeNode 11 72 9 [1,5,0,4,7,3,0,8,0,2] [] [] t54522 = true := by
  dsimp only [t54522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90424_ok,t90425_ok,t90426_ok,t90427_ok]
  decide +kernel
def t54521 : CertTree := (.conflictDup 3 5 5 7)
theorem t54521_ok : checkTreeNode 11 72 9 [1,5,0,4,7,3,8,0,0,2] [] [] t54521 = true := by
  decide +kernel
def t54520 : CertTree := (.conflictDup 0 3 3 6)
theorem t54520_ok : checkTreeNode 11 72 9 [1,5,8,4,7,3,0,0,0,2] [] [] t54520 = true := by
  decide +kernel
def t54519 : CertTree := (.dual 10002 [(1667,p 0x55544839839ca24418820c2),(1666,p 0xaa239ce)] [])
theorem t54519_ok : checkTreeNode 11 72 9 [1,5,0,4,7,3,0,0,0,2] [8] [] t54519 = true := by
  decide +kernel
def t54518 : CertTree := (.branch false t90420 [(4,t90421),(6,t90422),(7,t90423)])
theorem t54518_ok : checkTreeNode 11 72 9 [1,5,7,4,0,3,0,0,8,2] [] [] t54518 = true := by
  dsimp only [t54518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90420_ok,t90421_ok,t90422_ok,t90423_ok]
  decide +kernel
def t54517 : CertTree := (.branch false t90416 [(4,t90417),(6,t90418),(8,t90419)])
theorem t54517_ok : checkTreeNode 11 72 9 [1,5,7,4,0,3,0,8,0,2] [] [] t54517 = true := by
  dsimp only [t54517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90416_ok,t90417_ok,t90418_ok,t90419_ok]
  decide +kernel
def t54516 : CertTree := (.conflictDup 2 4 5 7)
theorem t54516_ok : checkTreeNode 11 72 9 [1,5,7,4,0,3,8,0,0,2] [] [] t54516 = true := by
  decide +kernel
def t54515 : CertTree := (.conflictDup 2 4 4 6)
theorem t54515_ok : checkTreeNode 11 72 9 [1,5,7,4,8,3,0,0,0,2] [] [] t54515 = true := by
  decide +kernel
def t54514 : CertTree := (.dual 30 [(1,p 0xaaaa9473111ca40c51852882942),(2,p 0x2aaaa41cc3c62902946),(2,p 0x1554f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t54514_ok : checkTreeNode 11 72 9 [1,5,7,4,0,3,0,0,0,2] [8] [] t54514 = true := by
  decide +kernel
def t54513 : CertTree := (.conflictDup 5 7 7 9)
theorem t54513_ok : checkTreeNode 11 72 9 [1,0,4,0,0,3,8,6,5,2] [] [] t54513 = true := by
  decide +kernel
def t54512 : CertTree := (.conflictDup 4 6 7 9)
theorem t54512_ok : checkTreeNode 11 72 9 [1,0,4,0,8,3,0,6,5,2] [] [] t54512 = true := by
  decide +kernel
def t54511 : CertTree := (.branch false t90412 [(1,t90413),(4,t90414),(6,t90415)])
theorem t54511_ok : checkTreeNode 11 72 9 [1,0,4,8,0,3,0,6,5,2] [] [] t54511 = true := by
  dsimp only [t54511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90412_ok,t90413_ok,t90414_ok,t90415_ok]
  decide +kernel
def t54510 : CertTree := (.conflictDup 0 3 7 10)
theorem t54510_ok : checkTreeNode 11 72 9 [1,8,4,0,0,3,0,6,5,2] [] [] t54510 = true := by
  decide +kernel
def t54509 : CertTree := (.dual 10000 [(806,p 0x2a51cc44d1883122082),(323,p 0x2239cc34b10830e1882),(645,p 0x39ce34b10830e1882),(323,p 0x39ce34910830e1882)] [])
theorem t54509_ok : checkTreeNode 11 72 9 [1,0,4,0,0,3,0,6,5,2] [8] [] t54509 = true := by
  decide +kernel
def t54508 : CertTree := (.dual 10000 [(806,p 0x44d1883122082),(968,p 0x34b10830e1882),(323,p 0x34910830e1882)] [])
theorem t54508_ok : checkTreeNode 11 72 9 [1,0,4,0,0,3,6,8,5,2] [] [] t54508 = true := by
  decide +kernel
def t54507 : CertTree := (.advance 5 7 t90411)
theorem t54507_ok : checkTreeNode 11 72 9 [1,0,4,0,8,3,6,0,5,2] [] [] t54507 = true := by
  dsimp only [t54507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90411_ok]
  decide +kernel
def t54506 : CertTree := (.advance 5 7 t90410)
theorem t54506_ok : checkTreeNode 11 72 9 [1,0,4,8,0,3,6,0,5,2] [] [] t54506 = true := by
  dsimp only [t54506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90410_ok]
  decide +kernel
def t54505 : CertTree := (.conflictDup 0 2 5 7)
theorem t54505_ok : checkTreeNode 11 72 9 [1,8,4,0,0,3,6,0,5,2] [] [] t54505 = true := by
  decide +kernel
def t54504 : CertTree := (.dual 5000 [(347,p 0x54a41c520c44f1883122082),(139,p 0x54a41c520c3cd1483122082),(139,p 0x12840d10840e1882),(764,p 0xb10840a1082)] [])
theorem t54504_ok : checkTreeNode 11 72 9 [1,0,4,0,0,3,6,0,5,2] [8] [] t54504 = true := by
  decide +kernel
def t54503 : CertTree := (.advance 4 6 t90409)
theorem t54503_ok : checkTreeNode 11 72 9 [1,0,4,0,6,3,0,8,5,2] [] [] t54503 = true := by
  dsimp only [t54503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90409_ok]
  decide +kernel
def t54502 : CertTree := (.advance 4 6 t90408)
theorem t54502_ok : checkTreeNode 11 72 9 [1,0,4,0,6,3,8,0,5,2] [] [] t54502 = true := by
  dsimp only [t54502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90408_ok]
  decide +kernel
def t54501 : CertTree := (.advance 4 6 t90407)
theorem t54501_ok : checkTreeNode 11 72 9 [1,0,4,8,6,3,0,0,5,2] [] [] t54501 = true := by
  dsimp only [t54501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90407_ok]
  decide +kernel
def t54500 : CertTree := (.conflictDup 0 2 4 6)
theorem t54500_ok : checkTreeNode 11 72 9 [1,8,4,0,6,3,0,0,5,2] [] [] t54500 = true := by
  decide +kernel
def t54499 : CertTree := (.dual 10000 [(714,p 0x55524e60e728d1883122082),(1429,p 0x54f1ce60e728b10830e1882)] [])
theorem t54499_ok : checkTreeNode 11 72 9 [1,0,4,0,6,3,0,0,5,2] [8] [] t54499 = true := by
  decide +kernel
def t54498 : CertTree := (.branch false t90403 [(1,t90404),(4,t90405),(6,t90406)])
theorem t54498_ok : checkTreeNode 11 72 9 [1,0,4,6,0,3,0,8,5,2] [] [] t54498 = true := by
  dsimp only [t54498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90403_ok,t90404_ok,t90405_ok,t90406_ok]
  decide +kernel
def t54497 : CertTree := (.branch false t90399 [(1,t90400),(4,t90401),(7,t90402)])
theorem t54497_ok : checkTreeNode 11 72 9 [1,0,4,6,0,3,8,0,5,2] [] [] t54497 = true := by
  dsimp only [t54497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90399_ok,t90400_ok,t90401_ok,t90402_ok]
  decide +kernel
def t54496 : CertTree := (.branch false t90395 [(1,t90396),(6,t90397),(7,t90398)])
theorem t54496_ok : checkTreeNode 11 72 9 [1,0,4,6,8,3,0,0,5,2] [] [] t54496 = true := by
  dsimp only [t54496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90395_ok,t90396_ok,t90397_ok,t90398_ok]
  decide +kernel
def t54495 : CertTree := (.advance 0 2 t90394)
theorem t54495_ok : checkTreeNode 11 72 9 [1,8,4,6,0,3,0,0,5,2] [] [] t54495 = true := by
  dsimp only [t54495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90394_ok]
  decide +kernel
def t54494 : CertTree := (.dual 30 [(1,p 0x55528e622394818a3162882),(2,p 0x55520e61e314814a3122082),(2,p 0x2a78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t54494_ok : checkTreeNode 11 72 9 [1,0,4,6,0,3,0,0,5,2] [8] [] t54494 = true := by
  decide +kernel
def t28046 : CertTree := (.branch false t54534 [(2,t54535),(4,t54536),(6,t54537),(7,t54538)])
theorem t28046_ok : checkTreeNode 11 72 8 [1,5,0,4,0,3,0,0,7,2] [] [] t28046 = true := by
  dsimp only [t28046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54534_ok,t54535_ok,t54536_ok,t54537_ok,t54538_ok]
  decide +kernel
def t28045 : CertTree := (.branch false t54529 [(2,t54530),(4,t54531),(6,t54532),(8,t54533)])
theorem t28045_ok : checkTreeNode 11 72 8 [1,5,0,4,0,3,0,7,0,2] [] [] t28045 = true := by
  dsimp only [t28045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54529_ok,t54530_ok,t54531_ok,t54532_ok,t54533_ok]
  decide +kernel
def t28044 : CertTree := (.branch false t54524 [(2,t54525),(4,t54526),(7,t54527),(8,t54528)])
theorem t28044_ok : checkTreeNode 11 72 8 [1,5,0,4,0,3,7,0,0,2] [] [] t28044 = true := by
  dsimp only [t28044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54524_ok,t54525_ok,t54526_ok,t54527_ok,t54528_ok]
  decide +kernel
def t28043 : CertTree := (.branch false t54519 [(2,t54520),(6,t54521),(7,t54522),(8,t54523)])
theorem t28043_ok : checkTreeNode 11 72 8 [1,5,0,4,7,3,0,0,0,2] [] [] t28043 = true := by
  dsimp only [t28043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54519_ok,t54520_ok,t54521_ok,t54522_ok,t54523_ok]
  decide +kernel
def t28042 : CertTree := (.branch false t54514 [(4,t54515),(6,t54516),(7,t54517),(8,t54518)])
theorem t28042_ok : checkTreeNode 11 72 8 [1,5,7,4,0,3,0,0,0,2] [] [] t28042 = true := by
  dsimp only [t28042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54514_ok,t54515_ok,t54516_ok,t54517_ok,t54518_ok]
  decide +kernel
def t28041 : CertTree := (.dual 10002 [(1667,p 0x1555120e61e314824418820c2),(1666,p 0x1544739c294a)] [])
theorem t28041_ok : checkTreeNode 11 72 8 [1,5,0,4,0,3,0,0,0,2] [7] [] t28041 = true := by
  decide +kernel
def t28040 : CertTree := (.branch false t54509 [(1,t54510),(3,t54511),(4,t54512),(6,t54513)])
theorem t28040_ok : checkTreeNode 11 72 8 [1,0,4,0,0,3,0,6,5,2] [] [] t28040 = true := by
  dsimp only [t28040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54509_ok,t54510_ok,t54511_ok,t54512_ok,t54513_ok]
  decide +kernel
def t28039 : CertTree := (.branch false t54504 [(1,t54505),(3,t54506),(4,t54507),(7,t54508)])
theorem t28039_ok : checkTreeNode 11 72 8 [1,0,4,0,0,3,6,0,5,2] [] [] t28039 = true := by
  dsimp only [t28039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54504_ok,t54505_ok,t54506_ok,t54507_ok,t54508_ok]
  decide +kernel
def t28038 : CertTree := (.branch false t54499 [(1,t54500),(3,t54501),(6,t54502),(7,t54503)])
theorem t28038_ok : checkTreeNode 11 72 8 [1,0,4,0,6,3,0,0,5,2] [] [] t28038 = true := by
  dsimp only [t28038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54499_ok,t54500_ok,t54501_ok,t54502_ok,t54503_ok]
  decide +kernel
def t28037 : CertTree := (.branch false t54494 [(1,t54495),(4,t54496),(6,t54497),(7,t54498)])
theorem t28037_ok : checkTreeNode 11 72 8 [1,0,4,6,0,3,0,0,5,2] [] [] t28037 = true := by
  dsimp only [t28037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54494_ok,t54495_ok,t54496_ok,t54497_ok,t54498_ok]
  decide +kernel
def t11615 : CertTree := (.branch false t28041 [(2,t28042),(4,t28043),(6,t28044),(7,t28045),(8,t28046)])
theorem t11615_ok : checkTreeNode 11 72 7 [1,5,0,4,0,3,0,0,0,2] [] [] t11615 = true := by
  dsimp only [t11615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28041_ok,t28042_ok,t28043_ok,t28044_ok,t28045_ok,t28046_ok]
  decide +kernel
def t11614 : CertTree := (.advance 8 10 t28040)
theorem t11614_ok : checkTreeNode 11 72 7 [1,0,4,0,0,3,0,6,5,2] [] [] t11614 = true := by
  dsimp only [t11614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28040_ok]
  decide +kernel
def t11613 : CertTree := (.advance 8 10 t28039)
theorem t11613_ok : checkTreeNode 11 72 7 [1,0,4,0,0,3,6,0,5,2] [] [] t11613 = true := by
  dsimp only [t11613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28039_ok]
  decide +kernel
def t11612 : CertTree := (.advance 8 10 t28038)
theorem t11612_ok : checkTreeNode 11 72 7 [1,0,4,0,6,3,0,0,5,2] [] [] t11612 = true := by
  dsimp only [t11612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28038_ok]
  decide +kernel
def t11611 : CertTree := (.advance 8 10 t28037)
theorem t11611_ok : checkTreeNode 11 72 7 [1,0,4,6,0,3,0,0,5,2] [] [] t11611 = true := by
  dsimp only [t11611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28037_ok]
  decide +kernel
def t11610 : CertTree := (.conflictDup 0 2 8 10)
theorem t11610_ok : checkTreeNode 11 72 7 [1,6,4,0,0,3,0,0,5,2] [] [] t11610 = true := by
  decide +kernel
def t11609 : CertTree := (.dual 10000 [(490,p 0xaaa51cc44d1883122082),(392,p 0xaaa41cc3cd1883122082),(589,p 0xa9e39cc34b10830e1882),(588,p 0x89e39cc34910830e1882),(392,p 0x294a)] [])
theorem t11609_ok : checkTreeNode 11 72 7 [1,0,4,0,0,3,0,0,5,2] [6] [] t11609 = true := by
  decide +kernel
def t3676 : CertTree := (.advance 0 2 t11615)
theorem t3676_ok : checkTreeNode 11 72 6 [1,5,0,4,0,3,0,0,0,2] [] [] t3676 = true := by
  dsimp only [t3676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11615_ok]
  decide +kernel
def t3675 : CertTree := (.dual 10000 [(909,p 0x2aaaa41cc3c72905922082),(909,p 0x2aaa239cc34629048e1882),(455,p 0x29290a1082)] [])
theorem t3675_ok : checkTreeNode 11 72 6 [1,0,0,4,0,3,0,0,0,2] [5] [] t3675 = true := by
  decide +kernel
def t3674 : CertTree := (.branch false t11609 [(1,t11610),(3,t11611),(4,t11612),(6,t11613),(7,t11614)])
theorem t3674_ok : checkTreeNode 11 72 6 [1,0,4,0,0,3,0,0,5,2] [] [] t3674 = true := by
  dsimp only [t3674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11609_ok,t11610_ok,t11611_ok,t11612_ok,t11613_ok,t11614_ok]
  decide +kernel
end Pure11L72
