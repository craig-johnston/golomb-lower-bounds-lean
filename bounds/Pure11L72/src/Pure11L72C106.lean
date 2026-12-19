import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t221172 : CertTree := (.conflictDup 2 4 6 9)
theorem t221172_ok : checkTreeNode 11 72 15 [1,8,12,13,3,2,14,7,4,6] [] [] t221172 = true := by
  decide +kernel
def t221171 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t221171_ok : checkTreeNode 11 72 15 [1,8,12,13,3,2,0,7,4,6] [14] [] t221171 = true := by
  decide +kernel
def t221170 : CertTree := (.conflictDup 1 3 6 8)
theorem t221170_ok : checkTreeNode 11 72 15 [1,8,12,13,3,2,14,6,4,7] [] [] t221170 = true := by
  decide +kernel
def t221169 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t221169_ok : checkTreeNode 11 72 15 [1,8,12,13,3,2,0,6,4,7] [14] [] t221169 = true := by
  decide +kernel
def t209599 : CertTree := (.conflictDup 1 3 6 8)
theorem t209599_ok : checkTreeNode 11 72 14 [1,8,12,0,3,2,13,7,4,6] [] [] t209599 = true := by
  decide +kernel
def t209598 : CertTree := (.branch false t221171 [(6,t221172)])
theorem t209598_ok : checkTreeNode 11 72 14 [1,8,12,13,3,2,0,7,4,6] [] [] t209598 = true := by
  dsimp only [t209598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221171_ok,t221172_ok]
  decide +kernel
def t209597 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t209597_ok : checkTreeNode 11 72 14 [1,8,12,0,3,2,0,7,4,6] [13] [] t209597 = true := by
  decide +kernel
def t209596 : CertTree := (.conflictDup 2 5 7 10)
theorem t209596_ok : checkTreeNode 11 72 14 [1,7,11,9,3,2,0,13,4,6] [] [] t209596 = true := by
  decide +kernel
def t209595 : CertTree := (.conflictDup 1 3 4 7)
theorem t209595_ok : checkTreeNode 11 72 14 [1,7,11,9,3,2,13,0,4,6] [] [] t209595 = true := by
  decide +kernel
def t209594 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t209594_ok : checkTreeNode 11 72 14 [1,7,11,9,3,2,0,0,4,6] [13] [] t209594 = true := by
  decide +kernel
def t209593 : CertTree := (.conflictDup 0 3 5 8)
theorem t209593_ok : checkTreeNode 11 72 14 [1,8,12,0,3,2,13,6,4,7] [] [] t209593 = true := by
  decide +kernel
def t209592 : CertTree := (.branch false t221169 [(6,t221170)])
theorem t209592_ok : checkTreeNode 11 72 14 [1,8,12,13,3,2,0,6,4,7] [] [] t209592 = true := by
  dsimp only [t209592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221169_ok,t221170_ok]
  decide +kernel
def t209591 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t209591_ok : checkTreeNode 11 72 14 [1,8,12,0,3,2,0,6,4,7] [13] [] t209591 = true := by
  decide +kernel
def t209590 : CertTree := (.conflictDup 1 3 5 7)
theorem t209590_ok : checkTreeNode 11 72 14 [1,9,6,0,3,2,13,8,4,7] [] [] t209590 = true := by
  decide +kernel
def t209589 : CertTree := (.conflictDup 2 4 7 10)
theorem t209589_ok : checkTreeNode 11 72 14 [1,9,6,13,3,2,0,8,4,7] [] [] t209589 = true := by
  decide +kernel
def t209588 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t209588_ok : checkTreeNode 11 72 14 [1,9,6,0,3,2,0,8,4,7] [13] [] t209588 = true := by
  decide +kernel
def t187250 : CertTree := (.conflictDup 4 7 7 10)
theorem t187250_ok : checkTreeNode 11 72 13 [1,8,0,0,3,2,12,7,4,6] [] [] t187250 = true := by
  decide +kernel
def t187249 : CertTree := (.conflictDup 3 6 7 10)
theorem t187249_ok : checkTreeNode 11 72 13 [1,8,0,12,3,2,0,7,4,6] [] [] t187249 = true := by
  decide +kernel
def t187248 : CertTree := (.branch false t209597 [(3,t209598),(6,t209599)])
theorem t187248_ok : checkTreeNode 11 72 13 [1,8,12,0,3,2,0,7,4,6] [] [] t187248 = true := by
  dsimp only [t187248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209597_ok,t209598_ok,t209599_ok]
  decide +kernel
def t187247 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t187247_ok : checkTreeNode 11 72 13 [1,8,0,0,3,2,0,7,4,6] [12] [] t187247 = true := by
  decide +kernel
def t187246 : CertTree := (.conflictDup 3 5 5 7)
theorem t187246_ok : checkTreeNode 11 72 13 [1,7,0,11,3,2,12,9,4,6] [] [] t187246 = true := by
  decide +kernel
def t187245 : CertTree := (.conflictDup 1 3 7 10)
theorem t187245_ok : checkTreeNode 11 72 13 [1,7,12,11,3,2,0,9,4,6] [] [] t187245 = true := by
  decide +kernel
def t187244 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t187244_ok : checkTreeNode 11 72 13 [1,7,0,11,3,2,0,9,4,6] [12] [] t187244 = true := by
  decide +kernel
def t187243 : CertTree := (.branch false t209594 [(6,t209595),(7,t209596)])
theorem t187243_ok : checkTreeNode 11 72 13 [1,7,11,9,3,2,0,0,4,6] [] [] t187243 = true := by
  dsimp only [t187243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209594_ok,t209595_ok,t209596_ok]
  decide +kernel
def t187242 : CertTree := (.conflictDup 0 3 4 7)
theorem t187242_ok : checkTreeNode 11 72 13 [1,7,9,0,3,2,12,11,4,6] [] [] t187242 = true := by
  decide +kernel
def t187241 : CertTree := (.conflictDup 2 4 7 10)
theorem t187241_ok : checkTreeNode 11 72 13 [1,7,9,12,3,2,0,11,4,6] [] [] t187241 = true := by
  decide +kernel
def t187240 : CertTree := (.dual 11 [(1,p 0xa94730839478c41852082902)] [])
theorem t187240_ok : checkTreeNode 11 72 13 [1,7,9,0,3,2,0,11,4,6] [12] [] t187240 = true := by
  decide +kernel
def t187239 : CertTree := (.conflictDup 4 7 7 10)
theorem t187239_ok : checkTreeNode 11 72 13 [1,8,0,0,3,2,12,6,4,7] [] [] t187239 = true := by
  decide +kernel
def t187238 : CertTree := (.conflictDup 3 6 7 10)
theorem t187238_ok : checkTreeNode 11 72 13 [1,8,0,12,3,2,0,6,4,7] [] [] t187238 = true := by
  decide +kernel
def t187237 : CertTree := (.branch false t209591 [(3,t209592),(6,t209593)])
theorem t187237_ok : checkTreeNode 11 72 13 [1,8,12,0,3,2,0,6,4,7] [] [] t187237 = true := by
  dsimp only [t187237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209591_ok,t209592_ok,t209593_ok]
  decide +kernel
def t187236 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t187236_ok : checkTreeNode 11 72 13 [1,8,0,0,3,2,0,6,4,7] [12] [] t187236 = true := by
  decide +kernel
def t187235 : CertTree := (.branch false t209588 [(3,t209589),(6,t209590)])
theorem t187235_ok : checkTreeNode 11 72 13 [1,9,6,0,3,2,0,8,4,7] [] [] t187235 = true := by
  dsimp only [t187235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209588_ok,t209589_ok,t209590_ok]
  decide +kernel
def t187234 : CertTree := (.conflictDup 4 7 7 10)
theorem t187234_ok : checkTreeNode 11 72 13 [1,8,10,0,3,2,12,4,7,6] [] [] t187234 = true := by
  decide +kernel
def t187233 : CertTree := (.conflictDup 3 6 7 10)
theorem t187233_ok : checkTreeNode 11 72 13 [1,8,10,12,3,2,0,4,7,6] [] [] t187233 = true := by
  decide +kernel
def t187232 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t187232_ok : checkTreeNode 11 72 13 [1,8,10,0,3,2,0,4,7,6] [12] [] t187232 = true := by
  decide +kernel
def t156241 : CertTree := (.branch false t187247 [(2,t187248),(3,t187249),(6,t187250)])
theorem t156241_ok : checkTreeNode 11 72 12 [1,8,0,0,3,2,0,7,4,6] [] [] t156241 = true := by
  dsimp only [t156241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187247_ok,t187248_ok,t187249_ok,t187250_ok]
  decide +kernel
def t156240 : CertTree := (.conflictDup 1 3 7 9)
theorem t156240_ok : checkTreeNode 11 72 12 [1,8,7,0,3,2,0,11,4,6] [] [] t156240 = true := by
  decide +kernel
def t156239 : CertTree := (.conflictDup 0 3 4 7)
theorem t156239_ok : checkTreeNode 11 72 12 [1,8,7,0,3,2,11,0,4,6] [] [] t156239 = true := by
  decide +kernel
def t156238 : CertTree := (.conflictDup 0 3 3 6)
theorem t156238_ok : checkTreeNode 11 72 12 [1,8,7,11,3,2,0,0,4,6] [] [] t156238 = true := by
  decide +kernel
def t156237 : CertTree := (.dual 9 [(1,p 0xa9e39cc1ce51a2906),(2,p 0x153c73982908)] [])
theorem t156237_ok : checkTreeNode 11 72 12 [1,8,7,0,3,2,0,0,4,6] [11] [] t156237 = true := by
  decide +kernel
def t156236 : CertTree := (.conflictDup 5 7 7 9)
theorem t156236_ok : checkTreeNode 11 72 12 [1,7,0,0,3,2,11,9,4,6] [] [] t156236 = true := by
  decide +kernel
def t156235 : CertTree := (.branch false t187244 [(2,t187245),(6,t187246)])
theorem t156235_ok : checkTreeNode 11 72 12 [1,7,0,11,3,2,0,9,4,6] [] [] t156235 = true := by
  dsimp only [t156235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187244_ok,t187245_ok,t187246_ok]
  decide +kernel
def t156234 : CertTree := (.conflictDup 0 3 7 10)
theorem t156234_ok : checkTreeNode 11 72 12 [1,7,11,0,3,2,0,9,4,6] [] [] t156234 = true := by
  decide +kernel
def t156233 : CertTree := (.dual 9997 [(571,p 0x1528e614728f34618830c2),(858,p 0xf1ce60e728d1c318818c2),(285,p 0xe18c4)] [])
theorem t156233_ok : checkTreeNode 11 72 12 [1,7,0,0,3,2,0,9,4,6] [11] [] t156233 = true := by
  decide +kernel
def t156232 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t156232_ok : checkTreeNode 11 72 12 [1,7,0,9,3,2,0,11,4,6] [] [] t156232 = true := by
  decide +kernel
def t156231 : CertTree := (.dual 9997 [(714,p 0x15290714830a4144a083c618830c2),(715,p 0x18c6)] [])
theorem t156231_ok : checkTreeNode 11 72 12 [1,7,0,9,3,2,11,0,4,6] [] [] t156231 = true := by
  decide +kernel
def t156230 : CertTree := (.advance 3 5 t187243)
theorem t156230_ok : checkTreeNode 11 72 12 [1,7,11,9,3,2,0,0,4,6] [] [] t156230 = true := by
  dsimp only [t156230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187243_ok]
  decide +kernel
def t156229 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t156229_ok : checkTreeNode 11 72 12 [1,7,0,9,3,2,0,0,4,6] [11] [] t156229 = true := by
  decide +kernel
def t156228 : CertTree := (.branch false t187240 [(3,t187241),(6,t187242)])
theorem t156228_ok : checkTreeNode 11 72 12 [1,7,9,0,3,2,0,11,4,6] [] [] t156228 = true := by
  dsimp only [t156228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187240_ok,t187241_ok,t187242_ok]
  decide +kernel
def t156227 : CertTree := (.conflictDup 1 3 4 7)
theorem t156227_ok : checkTreeNode 11 72 12 [1,7,9,0,3,2,11,0,4,6] [] [] t156227 = true := by
  decide +kernel
def t156226 : CertTree := (.conflictDup 1 3 3 6)
theorem t156226_ok : checkTreeNode 11 72 12 [1,7,9,11,3,2,0,0,4,6] [] [] t156226 = true := by
  decide +kernel
def t156225 : CertTree := (.dual 9 [(1,p 0xa9e39cc1ce51a2906),(2,p 0x153c73982908)] [])
theorem t156225_ok : checkTreeNode 11 72 12 [1,7,9,0,3,2,0,0,4,6] [11] [] t156225 = true := by
  decide +kernel
def t156224 : CertTree := (.branch false t187236 [(2,t187237),(3,t187238),(6,t187239)])
theorem t156224_ok : checkTreeNode 11 72 12 [1,8,0,0,3,2,0,6,4,7] [] [] t156224 = true := by
  dsimp only [t156224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187236_ok,t187237_ok,t187238_ok,t187239_ok]
  decide +kernel
def t156223 : CertTree := (.advance 7 9 t187235)
theorem t156223_ok : checkTreeNode 11 72 12 [1,9,6,0,3,2,0,8,4,7] [] [] t156223 = true := by
  dsimp only [t156223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187235_ok]
  decide +kernel
def t156222 : CertTree := (.conflictDup 5 7 7 9)
theorem t156222_ok : checkTreeNode 11 72 12 [1,6,10,0,3,2,11,9,4,8] [] [] t156222 = true := by
  decide +kernel
def t156221 : CertTree := (.conflictDup 2 4 7 10)
theorem t156221_ok : checkTreeNode 11 72 12 [1,6,10,11,3,2,0,9,4,8] [] [] t156221 = true := by
  decide +kernel
def t156220 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t156220_ok : checkTreeNode 11 72 12 [1,6,10,0,3,2,0,9,4,8] [11] [] t156220 = true := by
  decide +kernel
def t156219 : CertTree := (.conflictDup 0 3 4 7)
theorem t156219_ok : checkTreeNode 11 72 12 [1,6,9,0,3,2,11,10,4,8] [] [] t156219 = true := by
  decide +kernel
def t156218 : CertTree := (.conflictDup 3 5 7 9)
theorem t156218_ok : checkTreeNode 11 72 12 [1,6,9,11,3,2,0,10,4,8] [] [] t156218 = true := by
  decide +kernel
def t156217 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t156217_ok : checkTreeNode 11 72 12 [1,6,9,0,3,2,0,10,4,8] [11] [] t156217 = true := by
  decide +kernel
def t156216 : CertTree := (.branch false t187232 [(3,t187233),(6,t187234)])
theorem t156216_ok : checkTreeNode 11 72 12 [1,8,10,0,3,2,0,4,7,6] [] [] t156216 = true := by
  dsimp only [t156216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187232_ok,t187233_ok,t187234_ok]
  decide +kernel
def t156215 : CertTree := (.conflictDup 0 3 5 8)
theorem t156215_ok : checkTreeNode 11 72 12 [1,9,7,0,3,2,11,4,8,6] [] [] t156215 = true := by
  decide +kernel
def t156214 : CertTree := (.conflictDup 3 5 8 10)
theorem t156214_ok : checkTreeNode 11 72 12 [1,9,7,11,3,2,0,4,8,6] [] [] t156214 = true := by
  decide +kernel
def t156213 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t156213_ok : checkTreeNode 11 72 12 [1,9,7,0,3,2,0,4,8,6] [11] [] t156213 = true := by
  decide +kernel
def t119012 : CertTree := (.advance 7 9 t156241)
theorem t119012_ok : checkTreeNode 11 72 11 [1,8,0,0,3,2,0,7,4,6] [] [] t119012 = true := by
  dsimp only [t119012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156241_ok]
  decide +kernel
def t119011 : CertTree := (.branch false t156237 [(3,t156238),(6,t156239),(7,t156240)])
theorem t119011_ok : checkTreeNode 11 72 11 [1,8,7,0,3,2,0,0,4,6] [] [] t119011 = true := by
  dsimp only [t119011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156237_ok,t156238_ok,t156239_ok,t156240_ok]
  decide +kernel
def t119010 : CertTree := (.branch false t156233 [(2,t156234),(3,t156235),(6,t156236)])
theorem t119010_ok : checkTreeNode 11 72 11 [1,7,0,0,3,2,0,9,4,6] [] [] t119010 = true := by
  dsimp only [t119010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156233_ok,t156234_ok,t156235_ok,t156236_ok]
  decide +kernel
def t119009 : CertTree := (.branch false t156229 [(2,t156230),(6,t156231),(7,t156232)])
theorem t119009_ok : checkTreeNode 11 72 11 [1,7,0,9,3,2,0,0,4,6] [] [] t119009 = true := by
  dsimp only [t119009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156229_ok,t156230_ok,t156231_ok,t156232_ok]
  decide +kernel
def t119008 : CertTree := (.branch false t156225 [(3,t156226),(6,t156227),(7,t156228)])
theorem t119008_ok : checkTreeNode 11 72 11 [1,7,9,0,3,2,0,0,4,6] [] [] t119008 = true := by
  dsimp only [t119008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156225_ok,t156226_ok,t156227_ok,t156228_ok]
  decide +kernel
def t119007 : CertTree := (.advance 8 10 t156224)
theorem t119007_ok : checkTreeNode 11 72 11 [1,8,0,0,3,2,0,6,4,7] [] [] t119007 = true := by
  dsimp only [t119007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156224_ok]
  decide +kernel
def t119006 : CertTree := (.advance 8 10 t156223)
theorem t119006_ok : checkTreeNode 11 72 11 [1,9,6,0,3,2,0,8,4,7] [] [] t119006 = true := by
  dsimp only [t119006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156223_ok]
  decide +kernel
def t119005 : CertTree := (.conflictDup 1 3 7 9)
theorem t119005_ok : checkTreeNode 11 72 11 [1,8,6,0,3,2,0,10,4,7] [] [] t119005 = true := by
  decide +kernel
def t119004 : CertTree := (.conflictDup 0 3 4 7)
theorem t119004_ok : checkTreeNode 11 72 11 [1,8,6,0,3,2,10,0,4,7] [] [] t119004 = true := by
  decide +kernel
def t119003 : CertTree := (.conflictDup 0 3 3 6)
theorem t119003_ok : checkTreeNode 11 72 11 [1,8,6,10,3,2,0,0,4,7] [] [] t119003 = true := by
  decide +kernel
def t119002 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t119002_ok : checkTreeNode 11 72 11 [1,8,6,0,3,2,0,0,4,7] [10] [] t119002 = true := by
  decide +kernel
def t119001 : CertTree := (.conflictDup 5 7 8 10)
theorem t119001_ok : checkTreeNode 11 72 11 [1,6,0,0,3,2,10,9,4,8] [] [] t119001 = true := by
  decide +kernel
def t119000 : CertTree := (.conflictDup 3 5 7 9)
theorem t119000_ok : checkTreeNode 11 72 11 [1,6,0,10,3,2,0,9,4,8] [] [] t119000 = true := by
  decide +kernel
def t118999 : CertTree := (.branch false t156220 [(3,t156221),(6,t156222)])
theorem t118999_ok : checkTreeNode 11 72 11 [1,6,10,0,3,2,0,9,4,8] [] [] t118999 = true := by
  dsimp only [t118999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156220_ok,t156221_ok,t156222_ok]
  decide +kernel
def t118998 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t118998_ok : checkTreeNode 11 72 11 [1,6,0,0,3,2,0,9,4,8] [10] [] t118998 = true := by
  decide +kernel
def t118997 : CertTree := (.branch false t156217 [(3,t156218),(6,t156219)])
theorem t118997_ok : checkTreeNode 11 72 11 [1,6,9,0,3,2,0,10,4,8] [] [] t118997 = true := by
  dsimp only [t118997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156217_ok,t156218_ok,t156219_ok]
  decide +kernel
def t118996 : CertTree := (.conflictDup 5 7 8 10)
theorem t118996_ok : checkTreeNode 11 72 11 [1,6,9,0,3,2,10,0,4,8] [] [] t118996 = true := by
  decide +kernel
def t118995 : CertTree := (.conflictDup 1 3 3 6)
theorem t118995_ok : checkTreeNode 11 72 11 [1,6,9,10,3,2,0,0,4,8] [] [] t118995 = true := by
  decide +kernel
def t118994 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t118994_ok : checkTreeNode 11 72 11 [1,6,9,0,3,2,0,0,4,8] [10] [] t118994 = true := by
  decide +kernel
def t118993 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t118993_ok : checkTreeNode 11 72 11 [1,8,0,0,3,2,10,4,7,6] [] [] t118993 = true := by
  decide +kernel
def t118992 : CertTree := (.conflictDup 3 5 8 10)
theorem t118992_ok : checkTreeNode 11 72 11 [1,8,0,10,3,2,0,4,7,6] [] [] t118992 = true := by
  decide +kernel
def t118991 : CertTree := (.advance 7 9 t156216)
theorem t118991_ok : checkTreeNode 11 72 11 [1,8,10,0,3,2,0,4,7,6] [] [] t118991 = true := by
  dsimp only [t118991, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156216_ok]
  decide +kernel
def t118990 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t118990_ok : checkTreeNode 11 72 11 [1,8,0,0,3,2,0,4,7,6] [10] [] t118990 = true := by
  decide +kernel
def t118989 : CertTree := (.branch false t156213 [(3,t156214),(6,t156215)])
theorem t118989_ok : checkTreeNode 11 72 11 [1,9,7,0,3,2,0,4,8,6] [] [] t118989 = true := by
  dsimp only [t118989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156213_ok,t156214_ok,t156215_ok]
  decide +kernel
def t80548 : CertTree := (.conflictDup 5 7 7 9)
theorem t80548_ok : checkTreeNode 11 72 10 [1,0,8,0,3,2,9,7,4,6] [] [] t80548 = true := by
  decide +kernel
def t80547 : CertTree := (.conflictDup 2 4 7 10)
theorem t80547_ok : checkTreeNode 11 72 10 [1,0,8,9,3,2,0,7,4,6] [] [] t80547 = true := by
  decide +kernel
def t80546 : CertTree := (.conflictDup 0 2 8 10)
theorem t80546_ok : checkTreeNode 11 72 10 [1,9,8,0,3,2,0,7,4,6] [] [] t80546 = true := by
  decide +kernel
def t80545 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t80545_ok : checkTreeNode 11 72 10 [1,0,8,0,3,2,0,7,4,6] [9] [] t80545 = true := by
  decide +kernel
def t80544 : CertTree := (.advance 8 10 t119012)
theorem t80544_ok : checkTreeNode 11 72 10 [1,8,0,0,3,2,0,7,4,6] [] [] t80544 = true := by
  dsimp only [t80544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119012_ok]
  decide +kernel
def t80543 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t80543_ok : checkTreeNode 11 72 10 [1,0,7,0,3,2,9,8,4,6] [] [] t80543 = true := by
  decide +kernel
def t80542 : CertTree := (.conflictDup 3 5 7 9)
theorem t80542_ok : checkTreeNode 11 72 10 [1,0,7,9,3,2,0,8,4,6] [] [] t80542 = true := by
  decide +kernel
def t80541 : CertTree := (.conflictDup 0 2 8 10)
theorem t80541_ok : checkTreeNode 11 72 10 [1,9,7,0,3,2,0,8,4,6] [] [] t80541 = true := by
  decide +kernel
def t80540 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t80540_ok : checkTreeNode 11 72 10 [1,0,7,0,3,2,0,8,4,6] [9] [] t80540 = true := by
  decide +kernel
def t80539 : CertTree := (.advance 8 10 t119011)
theorem t80539_ok : checkTreeNode 11 72 10 [1,8,7,0,3,2,0,0,4,6] [] [] t80539 = true := by
  dsimp only [t80539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119011_ok]
  decide +kernel
def t80538 : CertTree := (.advance 8 10 t119010)
theorem t80538_ok : checkTreeNode 11 72 10 [1,7,0,0,3,2,0,9,4,6] [] [] t80538 = true := by
  dsimp only [t80538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119010_ok]
  decide +kernel
def t80537 : CertTree := (.dual 1 [(1,p 0x21081218c6)] [])
theorem t80537_ok : checkTreeNode 11 72 10 [1,7,0,0,3,2,9,0,4,6] [] [] t80537 = true := by
  decide +kernel
def t80536 : CertTree := (.advance 8 10 t119009)
theorem t80536_ok : checkTreeNode 11 72 10 [1,7,0,9,3,2,0,0,4,6] [] [] t80536 = true := by
  dsimp only [t80536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119009_ok]
  decide +kernel
def t80535 : CertTree := (.advance 8 10 t119008)
theorem t80535_ok : checkTreeNode 11 72 10 [1,7,9,0,3,2,0,0,4,6] [] [] t80535 = true := by
  dsimp only [t80535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119008_ok]
  decide +kernel
def t80534 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t80534_ok : checkTreeNode 11 72 10 [1,7,0,0,3,2,0,0,4,6] [9] [] t80534 = true := by
  decide +kernel
def t80533 : CertTree := (.conflictDup 5 7 8 10)
theorem t80533_ok : checkTreeNode 11 72 10 [1,0,8,0,3,2,9,6,4,7] [] [] t80533 = true := by
  decide +kernel
def t80532 : CertTree := (.conflictDup 2 4 7 10)
theorem t80532_ok : checkTreeNode 11 72 10 [1,0,8,9,3,2,0,6,4,7] [] [] t80532 = true := by
  decide +kernel
def t80531 : CertTree := (.conflictDup 1 3 7 10)
theorem t80531_ok : checkTreeNode 11 72 10 [1,9,8,0,3,2,0,6,4,7] [] [] t80531 = true := by
  decide +kernel
def t80530 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t80530_ok : checkTreeNode 11 72 10 [1,0,8,0,3,2,0,6,4,7] [9] [] t80530 = true := by
  decide +kernel
def t80529 : CertTree := (.advance 7 9 t119007)
theorem t80529_ok : checkTreeNode 11 72 10 [1,8,0,0,3,2,0,6,4,7] [] [] t80529 = true := by
  dsimp only [t80529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119007_ok]
  decide +kernel
def t80528 : CertTree := (.conflictDup 5 7 8 10)
theorem t80528_ok : checkTreeNode 11 72 10 [1,0,6,0,3,2,9,8,4,7] [] [] t80528 = true := by
  decide +kernel
def t80527 : CertTree := (.conflictDup 3 5 7 9)
theorem t80527_ok : checkTreeNode 11 72 10 [1,0,6,9,3,2,0,8,4,7] [] [] t80527 = true := by
  decide +kernel
def t80526 : CertTree := (.advance 0 2 t119006)
theorem t80526_ok : checkTreeNode 11 72 10 [1,9,6,0,3,2,0,8,4,7] [] [] t80526 = true := by
  dsimp only [t80526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119006_ok]
  decide +kernel
def t80525 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t80525_ok : checkTreeNode 11 72 10 [1,0,6,0,3,2,0,8,4,7] [9] [] t80525 = true := by
  decide +kernel
def t80524 : CertTree := (.branch false t119002 [(3,t119003),(6,t119004),(7,t119005)])
theorem t80524_ok : checkTreeNode 11 72 10 [1,8,6,0,3,2,0,0,4,7] [] [] t80524 = true := by
  dsimp only [t80524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119002_ok,t119003_ok,t119004_ok,t119005_ok]
  decide +kernel
def t80523 : CertTree := (.branch false t118998 [(2,t118999),(3,t119000),(6,t119001)])
theorem t80523_ok : checkTreeNode 11 72 10 [1,6,0,0,3,2,0,9,4,8] [] [] t80523 = true := by
  dsimp only [t80523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118998_ok,t118999_ok,t119000_ok,t119001_ok]
  decide +kernel
def t80522 : CertTree := (.dual 3 [(1,p 0x990838d1c318818c2)] [])
theorem t80522_ok : checkTreeNode 11 72 10 [1,6,0,0,3,2,9,0,4,8] [] [] t80522 = true := by
  decide +kernel
def t80521 : CertTree := (.conflictDup 3 5 8 10)
theorem t80521_ok : checkTreeNode 11 72 10 [1,6,0,9,3,2,0,0,4,8] [] [] t80521 = true := by
  decide +kernel
def t80520 : CertTree := (.branch false t118994 [(3,t118995),(6,t118996),(7,t118997)])
theorem t80520_ok : checkTreeNode 11 72 10 [1,6,9,0,3,2,0,0,4,8] [] [] t80520 = true := by
  dsimp only [t80520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118994_ok,t118995_ok,t118996_ok,t118997_ok]
  decide +kernel
def t80519 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t80519_ok : checkTreeNode 11 72 10 [1,6,0,0,3,2,0,0,4,8] [9] [] t80519 = true := by
  decide +kernel
def t80518 : CertTree := (.conflictDup 6 8 8 10)
theorem t80518_ok : checkTreeNode 11 72 10 [1,0,8,0,3,2,9,4,7,6] [] [] t80518 = true := by
  decide +kernel
def t80517 : CertTree := (.conflictDup 2 4 7 10)
theorem t80517_ok : checkTreeNode 11 72 10 [1,0,8,9,3,2,0,4,7,6] [] [] t80517 = true := by
  decide +kernel
def t80516 : CertTree := (.conflictDup 1 3 7 10)
theorem t80516_ok : checkTreeNode 11 72 10 [1,9,8,0,3,2,0,4,7,6] [] [] t80516 = true := by
  decide +kernel
def t80515 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t80515_ok : checkTreeNode 11 72 10 [1,0,8,0,3,2,0,4,7,6] [9] [] t80515 = true := by
  decide +kernel
def t80514 : CertTree := (.branch false t118990 [(2,t118991),(3,t118992),(6,t118993)])
theorem t80514_ok : checkTreeNode 11 72 10 [1,8,0,0,3,2,0,4,7,6] [] [] t80514 = true := by
  dsimp only [t80514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118990_ok,t118991_ok,t118992_ok,t118993_ok]
  decide +kernel
def t80513 : CertTree := (.conflictDup 4 7 8 10)
theorem t80513_ok : checkTreeNode 11 72 10 [1,0,7,0,3,2,9,4,8,6] [] [] t80513 = true := by
  decide +kernel
def t80512 : CertTree := (.conflictDup 3 6 8 10)
theorem t80512_ok : checkTreeNode 11 72 10 [1,0,7,9,3,2,0,4,8,6] [] [] t80512 = true := by
  decide +kernel
def t80511 : CertTree := (.advance 0 2 t118989)
theorem t80511_ok : checkTreeNode 11 72 10 [1,9,7,0,3,2,0,4,8,6] [] [] t80511 = true := by
  dsimp only [t80511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118989_ok]
  decide +kernel
def t80510 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t80510_ok : checkTreeNode 11 72 10 [1,0,7,0,3,2,0,4,8,6] [9] [] t80510 = true := by
  decide +kernel
def t46940 : CertTree := (.conflictDup 5 8 8 10)
theorem t46940_ok : checkTreeNode 11 72 9 [1,0,4,0,0,2,3,8,7,6] [] [] t46940 = true := by
  decide +kernel
def t46939 : CertTree := (.conflictDup 4 7 8 10)
theorem t46939_ok : checkTreeNode 11 72 9 [1,0,4,0,8,2,3,0,7,6] [] [] t46939 = true := by
  decide +kernel
def t46938 : CertTree := (.dual 9998 [(588,p 0x2a520e29061e39481ca3122082),(588,p 0x2a520e25061e394818a3122082),(1471,p 0xa1082)] [])
theorem t46938_ok : checkTreeNode 11 72 9 [1,0,4,8,0,2,3,0,7,6] [] [] t46938 = true := by
  decide +kernel
def t46937 : CertTree := (.conflictDup 0 3 8 10)
theorem t46937_ok : checkTreeNode 11 72 9 [1,8,4,0,0,2,3,0,7,6] [] [] t46937 = true := by
  decide +kernel
def t46936 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t46936_ok : checkTreeNode 11 72 9 [1,0,4,0,0,2,3,0,7,6] [8] [] t46936 = true := by
  decide +kernel
def t46935 : CertTree := (.conflictDup 5 8 8 10)
theorem t46935_ok : checkTreeNode 11 72 9 [1,0,4,0,0,2,3,8,6,7] [] [] t46935 = true := by
  decide +kernel
def t46934 : CertTree := (.conflictDup 4 7 8 10)
theorem t46934_ok : checkTreeNode 11 72 9 [1,0,4,0,8,2,3,0,6,7] [] [] t46934 = true := by
  decide +kernel
def t46933 : CertTree := (.dual 9998 [(588,p 0x2a520e29061e39481ca3122082),(588,p 0x2a520e25061e394818a3122082),(1471,p 0xa1082)] [])
theorem t46933_ok : checkTreeNode 11 72 9 [1,0,4,8,0,2,3,0,6,7] [] [] t46933 = true := by
  decide +kernel
def t46932 : CertTree := (.conflictDup 0 3 8 10)
theorem t46932_ok : checkTreeNode 11 72 9 [1,8,4,0,0,2,3,0,6,7] [] [] t46932 = true := by
  decide +kernel
def t46931 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t46931_ok : checkTreeNode 11 72 9 [1,0,4,0,0,2,3,0,6,7] [8] [] t46931 = true := by
  decide +kernel
def t46891 : CertTree := (.conflictDup 5 7 8 10)
theorem t46891_ok : checkTreeNode 11 72 9 [1,0,0,0,3,2,8,7,4,6] [] [] t46891 = true := by
  decide +kernel
def t46890 : CertTree := (.conflictDup 3 5 7 9)
theorem t46890_ok : checkTreeNode 11 72 9 [1,0,0,8,3,2,0,7,4,6] [] [] t46890 = true := by
  decide +kernel
def t46889 : CertTree := (.branch false t80545 [(1,t80546),(3,t80547),(6,t80548)])
theorem t46889_ok : checkTreeNode 11 72 9 [1,0,8,0,3,2,0,7,4,6] [] [] t46889 = true := by
  dsimp only [t46889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80545_ok,t80546_ok,t80547_ok,t80548_ok]
  decide +kernel
def t46888 : CertTree := (.advance 0 2 t80544)
theorem t46888_ok : checkTreeNode 11 72 9 [1,8,0,0,3,2,0,7,4,6] [] [] t46888 = true := by
  dsimp only [t46888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80544_ok]
  decide +kernel
def t46887 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t46887_ok : checkTreeNode 11 72 9 [1,0,0,0,3,2,0,7,4,6] [8] [] t46887 = true := by
  decide +kernel
def t46886 : CertTree := (.branch false t80540 [(1,t80541),(3,t80542),(6,t80543)])
theorem t46886_ok : checkTreeNode 11 72 9 [1,0,7,0,3,2,0,8,4,6] [] [] t46886 = true := by
  dsimp only [t46886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80540_ok,t80541_ok,t80542_ok,t80543_ok]
  decide +kernel
def t46885 : CertTree := (.conflictDup 5 7 8 10)
theorem t46885_ok : checkTreeNode 11 72 9 [1,0,7,0,3,2,8,0,4,6] [] [] t46885 = true := by
  decide +kernel
def t46884 : CertTree := (.dual 4 [(1,p 0xaa239cc1ce50e1882)] [])
theorem t46884_ok : checkTreeNode 11 72 9 [1,0,7,8,3,2,0,0,4,6] [] [] t46884 = true := by
  decide +kernel
def t46883 : CertTree := (.advance 0 2 t80539)
theorem t46883_ok : checkTreeNode 11 72 9 [1,8,7,0,3,2,0,0,4,6] [] [] t46883 = true := by
  dsimp only [t46883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80539_ok]
  decide +kernel
def t46882 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t46882_ok : checkTreeNode 11 72 9 [1,0,7,0,3,2,0,0,4,6] [8] [] t46882 = true := by
  decide +kernel
def t46881 : CertTree := (.branch false t80534 [(2,t80535),(3,t80536),(6,t80537),(7,t80538)])
theorem t46881_ok : checkTreeNode 11 72 9 [1,7,0,0,3,2,0,0,4,6] [] [] t46881 = true := by
  dsimp only [t46881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80534_ok,t80535_ok,t80536_ok,t80537_ok,t80538_ok]
  decide +kernel
def t46880 : CertTree := (.conflictDup 5 7 7 9)
theorem t46880_ok : checkTreeNode 11 72 9 [1,0,0,0,3,2,8,6,4,7] [] [] t46880 = true := by
  decide +kernel
def t46879 : CertTree := (.conflictDup 3 5 8 10)
theorem t46879_ok : checkTreeNode 11 72 9 [1,0,0,8,3,2,0,6,4,7] [] [] t46879 = true := by
  decide +kernel
def t46878 : CertTree := (.branch false t80530 [(1,t80531),(3,t80532),(6,t80533)])
theorem t46878_ok : checkTreeNode 11 72 9 [1,0,8,0,3,2,0,6,4,7] [] [] t46878 = true := by
  dsimp only [t46878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80530_ok,t80531_ok,t80532_ok,t80533_ok]
  decide +kernel
def t46877 : CertTree := (.advance 0 2 t80529)
theorem t46877_ok : checkTreeNode 11 72 9 [1,8,0,0,3,2,0,6,4,7] [] [] t46877 = true := by
  dsimp only [t46877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80529_ok]
  decide +kernel
def t46876 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t46876_ok : checkTreeNode 11 72 9 [1,0,0,0,3,2,0,6,4,7] [8] [] t46876 = true := by
  decide +kernel
def t46875 : CertTree := (.branch false t80525 [(1,t80526),(3,t80527),(6,t80528)])
theorem t46875_ok : checkTreeNode 11 72 9 [1,0,6,0,3,2,0,8,4,7] [] [] t46875 = true := by
  dsimp only [t46875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80525_ok,t80526_ok,t80527_ok,t80528_ok]
  decide +kernel
def t46874 : CertTree := (.dual 9998 [(714,p 0x2a520e290614828f1c831a3082),(1429,p 0x21080a1082)] [])
theorem t46874_ok : checkTreeNode 11 72 9 [1,0,6,0,3,2,8,0,4,7] [] [] t46874 = true := by
  decide +kernel
def t46873 : CertTree := (.conflictDup 3 5 8 10)
theorem t46873_ok : checkTreeNode 11 72 9 [1,0,6,8,3,2,0,0,4,7] [] [] t46873 = true := by
  decide +kernel
def t46872 : CertTree := (.advance 0 2 t80524)
theorem t46872_ok : checkTreeNode 11 72 9 [1,8,6,0,3,2,0,0,4,7] [] [] t46872 = true := by
  dsimp only [t46872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80524_ok]
  decide +kernel
def t46871 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t46871_ok : checkTreeNode 11 72 9 [1,0,6,0,3,2,0,0,4,7] [8] [] t46871 = true := by
  decide +kernel
def t46870 : CertTree := (.branch false t80519 [(2,t80520),(3,t80521),(6,t80522),(7,t80523)])
theorem t46870_ok : checkTreeNode 11 72 9 [1,6,0,0,3,2,0,0,4,8] [] [] t46870 = true := by
  dsimp only [t46870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80519_ok,t80520_ok,t80521_ok,t80522_ok,t80523_ok]
  decide +kernel
def t46869 : CertTree := (.dual 13 [(1,p 0x15294914a41528e614728f34618830c2)] [])
theorem t46869_ok : checkTreeNode 11 72 9 [1,6,0,0,3,2,0,8,4,0] [] [] t46869 = true := by
  decide +kernel
def t46868 : CertTree := (.dual 10007 [(556,p 0x1529492a520e29061482913c718838c2),(555,p 0xa94a49325071083091c318818c2)] [])
theorem t46868_ok : checkTreeNode 11 72 9 [1,6,0,0,3,2,8,0,4,0] [] [] t46868 = true := by
  decide +kernel
def t46867 : CertTree := (.dual 12 [(1,p 0x1529492aa92730939441c834618830c2)] [])
theorem t46867_ok : checkTreeNode 11 72 9 [1,6,0,8,3,2,0,0,4,0] [] [] t46867 = true := by
  decide +kernel
def t46866 : CertTree := (.dual 9998 [(714,p 0x1529492aa94730a39478e41862083102),(715,p 0x54a5244a10),(3571,p 0x5294)] [])
theorem t46866_ok : checkTreeNode 11 72 9 [1,6,8,0,3,2,0,0,4,0] [] [] t46866 = true := by
  decide +kernel
def t46865 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t46865_ok : checkTreeNode 11 72 9 [1,6,0,0,3,2,0,0,4,0] [8] [] t46865 = true := by
  decide +kernel
def t46864 : CertTree := (.conflictDup 4 7 8 10)
theorem t46864_ok : checkTreeNode 11 72 9 [1,0,0,0,3,2,8,4,7,6] [] [] t46864 = true := by
  decide +kernel
def t46863 : CertTree := (.conflictDup 3 6 8 10)
theorem t46863_ok : checkTreeNode 11 72 9 [1,0,0,8,3,2,0,4,7,6] [] [] t46863 = true := by
  decide +kernel
def t46862 : CertTree := (.branch false t80515 [(1,t80516),(3,t80517),(6,t80518)])
theorem t46862_ok : checkTreeNode 11 72 9 [1,0,8,0,3,2,0,4,7,6] [] [] t46862 = true := by
  dsimp only [t46862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80515_ok,t80516_ok,t80517_ok,t80518_ok]
  decide +kernel
def t46861 : CertTree := (.advance 0 2 t80514)
theorem t46861_ok : checkTreeNode 11 72 9 [1,8,0,0,3,2,0,4,7,6] [] [] t46861 = true := by
  dsimp only [t46861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80514_ok]
  decide +kernel
def t46860 : CertTree := (.dual 30 [(1,p 0x2a51cc20e51e6962882),(2,p 0x2a41cc1ce51a5922082),(2,p 0xf1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t46860_ok : checkTreeNode 11 72 9 [1,0,0,0,3,2,0,4,7,6] [8] [] t46860 = true := by
  decide +kernel
def t46859 : CertTree := (.branch false t80510 [(1,t80511),(3,t80512),(6,t80513)])
theorem t46859_ok : checkTreeNode 11 72 9 [1,0,7,0,3,2,0,4,8,6] [] [] t46859 = true := by
  dsimp only [t46859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80510_ok,t80511_ok,t80512_ok,t80513_ok]
  decide +kernel
def t46858 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t46858_ok : checkTreeNode 11 72 9 [1,0,7,0,3,2,8,4,0,6] [] [] t46858 = true := by
  decide +kernel
def t46857 : CertTree := (.dual 4 [(1,p 0x1529282239cc1ce50e1882)] [])
theorem t46857_ok : checkTreeNode 11 72 9 [1,0,7,8,3,2,0,4,0,6] [] [] t46857 = true := by
  decide +kernel
def t46856 : CertTree := (.dual 10005 [(667,p 0x54a4a0a94730a39488e41862083102),(3333,p 0x4a52)] [])
theorem t46856_ok : checkTreeNode 11 72 9 [1,8,7,0,3,2,0,4,0,6] [] [] t46856 = true := by
  decide +kernel
def t46855 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t46855_ok : checkTreeNode 11 72 9 [1,0,7,0,3,2,0,4,0,6] [8] [] t46855 = true := by
  decide +kernel
def t23460 : CertTree := (.branch false t46936 [(1,t46937),(3,t46938),(4,t46939),(7,t46940)])
theorem t23460_ok : checkTreeNode 11 72 8 [1,0,4,0,0,2,3,0,7,6] [] [] t23460 = true := by
  dsimp only [t23460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46936_ok,t46937_ok,t46938_ok,t46939_ok,t46940_ok]
  decide +kernel
def t23459 : CertTree := (.dual 5001 [(469,p 0xa94940a49c524c44f1883122082),(156,p 0xa94940a49c524c44b1083122082)] [])
theorem t23459_ok : checkTreeNode 11 72 8 [1,0,4,0,0,2,3,7,0,6] [] [] t23459 = true := by
  decide +kernel
def t23458 : CertTree := (.dual 5002 [(80,p 0xaaa520e290614828f1c831e3882),(319,p 0xaaa520e290612828f1c83122082),(532,p 0x2a421010840e1882)] [])
theorem t23458_ok : checkTreeNode 11 72 8 [1,0,4,0,7,2,3,0,0,6] [] [] t23458 = true := by
  decide +kernel
def t23457 : CertTree := (.dual 25 [(1,p 0xaaa520e29061e39481ca3122082),(1,p 0xaaa520e29061e394818a3122082),(1,p 0xaaa4a0e25061e394818a3122082),(3,p 0x25290a1082)] [])
theorem t23457_ok : checkTreeNode 11 72 8 [1,0,4,7,0,2,3,0,0,6] [] [] t23457 = true := by
  decide +kernel
def t23456 : CertTree := (.dual 8 [(1,p 0x2a89083884187922106),(1,p 0x2a89083884186922106),(1,p 0x5484206922106),(1,p 0x5484205922106)] [])
theorem t23456_ok : checkTreeNode 11 72 8 [1,7,4,0,0,2,3,0,0,6] [] [] t23456 = true := by
  decide +kernel
def t23455 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f1883162882),(2,p 0x1554a41c420c3cd1483122082),(2,p 0xa94840d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t23455_ok : checkTreeNode 11 72 8 [1,0,4,0,0,2,3,0,0,6] [7] [] t23455 = true := by
  decide +kernel
def t23454 : CertTree := (.branch false t46931 [(1,t46932),(3,t46933),(4,t46934),(7,t46935)])
theorem t23454_ok : checkTreeNode 11 72 8 [1,0,4,0,0,2,3,0,6,7] [] [] t23454 = true := by
  dsimp only [t23454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46931_ok,t46932_ok,t46933_ok,t46934_ok,t46935_ok]
  decide +kernel
def t23453 : CertTree := (.dual 30 [(1,p 0x15294914a40a51c528c44f1883162882),(2,p 0xa94a48a520528e3cd1483122082),(2,p 0x15294914a40d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t23453_ok : checkTreeNode 11 72 8 [1,0,4,0,0,2,3,7,6,0] [] [] t23453 = true := by
  decide +kernel
def t23452 : CertTree := (.dual 10005 [(556,p 0x1529492a520e290610828f1c831a2082),(1111,p 0xa94a49321071083091083121882),(4444,p 0x5294)] [])
theorem t23452_ok : checkTreeNode 11 72 8 [1,0,4,0,7,2,3,0,6,0] [] [] t23452 = true := by
  decide +kernel
def t23451 : CertTree := (.dual 9999 [(667,p 0x1529492a520e25061e394814a3162082),(666,p 0x1529492a520e21061e394814a3122082),(1334,p 0xa5281084),(3333,p 0x5294)] [])
theorem t23451_ok : checkTreeNode 11 72 8 [1,0,4,7,0,2,3,0,6,0] [] [] t23451 = true := by
  decide +kernel
def t23450 : CertTree := (.dual 10005 [(556,p 0x1529492a520e29062278e41862082102),(1111,p 0xa94a493210710830f24420c2104),(4444,p 0x5294)] [])
theorem t23450_ok : checkTreeNode 11 72 8 [1,7,4,0,0,2,3,0,6,0] [] [] t23450 = true := by
  decide +kernel
def t23449 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c44f1883162882),(2,p 0x2a529254a41c420c3cd1483122082),(2,p 0x15294914840d14840e1882),(1,p 0xa94a48b10840a1082),(9,p 0x5294)] [])
theorem t23449_ok : checkTreeNode 11 72 8 [1,0,4,0,0,2,3,0,6,0] [7] [] t23449 = true := by
  decide +kernel
def t23429 : CertTree := (.branch false t46887 [(1,t46888),(2,t46889),(3,t46890),(6,t46891)])
theorem t23429_ok : checkTreeNode 11 72 8 [1,0,0,0,3,2,0,7,4,6] [] [] t23429 = true := by
  dsimp only [t23429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46887_ok,t46888_ok,t46889_ok,t46890_ok,t46891_ok]
  decide +kernel
def t23428 : CertTree := (.dual 9998 [(611,p 0x54a41c520c29051e79a3082),(222,p 0x54a41c520c29051e48e1882),(334,p 0x1238a1082),(833,p 0x38a1082),(333,p 0xa1082)] [])
theorem t23428_ok : checkTreeNode 11 72 8 [1,0,0,0,3,2,7,0,4,6] [] [] t23428 = true := by
  decide +kernel
def t23427 : CertTree := (.conflictDup 3 5 8 10)
theorem t23427_ok : checkTreeNode 11 72 8 [1,0,0,7,3,2,0,0,4,6] [] [] t23427 = true := by
  decide +kernel
def t23426 : CertTree := (.branch false t46882 [(1,t46883),(3,t46884),(6,t46885),(7,t46886)])
theorem t23426_ok : checkTreeNode 11 72 8 [1,0,7,0,3,2,0,0,4,6] [] [] t23426 = true := by
  dsimp only [t23426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46882_ok,t46883_ok,t46884_ok,t46885_ok,t46886_ok]
  decide +kernel
def t23425 : CertTree := (.advance 0 2 t46881)
theorem t23425_ok : checkTreeNode 11 72 8 [1,7,0,0,3,2,0,0,4,6] [] [] t23425 = true := by
  dsimp only [t23425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46881_ok]
  decide +kernel
def t23424 : CertTree := (.dual 30 [(1,p 0xaaa51cc20e51e6962882),(2,p 0xaaa41cc1ce51a5922082),(2,p 0x54f1ce61638e1882),(1,p 0x39ce10840a1082)] [])
theorem t23424_ok : checkTreeNode 11 72 8 [1,0,0,0,3,2,0,0,4,6] [7] [] t23424 = true := by
  decide +kernel
def t23423 : CertTree := (.branch false t46876 [(1,t46877),(2,t46878),(3,t46879),(6,t46880)])
theorem t23423_ok : checkTreeNode 11 72 8 [1,0,0,0,3,2,0,6,4,7] [] [] t23423 = true := by
  dsimp only [t23423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46876_ok,t46877_ok,t46878_ok,t46879_ok,t46880_ok]
  decide +kernel
def t23422 : CertTree := (.dual 30 [(1,p 0xa94a48a520528e29461e6962882),(2,p 0x54a524529029471a5922082),(2,p 0x2a529229481638e1882),(1,p 0x2a529210840a1082),(9,p 0x5294)] [])
theorem t23422_ok : checkTreeNode 11 72 8 [1,0,0,0,3,2,7,6,4,0] [] [] t23422 = true := by
  decide +kernel
def t23421 : CertTree := (.conflictDup 3 5 7 9)
theorem t23421_ok : checkTreeNode 11 72 8 [1,0,0,7,3,2,0,6,4,0] [] [] t23421 = true := by
  decide +kernel
def t23420 : CertTree := (.dual 9998 [(769,p 0x15294914a41528e614728f18831a3082),(1154,p 0x294a0a1082)] [])
theorem t23420_ok : checkTreeNode 11 72 8 [1,0,7,0,3,2,0,6,4,0] [] [] t23420 = true := by
  decide +kernel
def t23419 : CertTree := (.dual 9999 [(769,p 0x15294914a41528e614728f34618830c2),(769,p 0xa52818c6),(4616,p 0x5294)] [])
theorem t23419_ok : checkTreeNode 11 72 8 [1,7,0,0,3,2,0,6,4,0] [] [] t23419 = true := by
  decide +kernel
def t23418 : CertTree := (.dual 30 [(1,p 0x2a529229482a51cc20e51e6962882),(2,p 0x2a529229482a41cc1ce51a5922082),(2,p 0x15294914a40f1ce61638e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t23418_ok : checkTreeNode 11 72 8 [1,0,0,0,3,2,0,6,4,0] [7] [] t23418 = true := by
  decide +kernel
def t23417 : CertTree := (.branch false t46871 [(1,t46872),(3,t46873),(6,t46874),(7,t46875)])
theorem t23417_ok : checkTreeNode 11 72 8 [1,0,6,0,3,2,0,0,4,7] [] [] t23417 = true := by
  dsimp only [t23417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46871_ok,t46872_ok,t46873_ok,t46874_ok,t46875_ok]
  decide +kernel
def t23416 : CertTree := (.dual 9998 [(769,p 0x15294914a41528e614728f18831a3082),(1154,p 0x294a0a1082)] [])
theorem t23416_ok : checkTreeNode 11 72 8 [1,0,6,0,3,2,0,7,4,0] [] [] t23416 = true := by
  decide +kernel
def t23415 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t23415_ok : checkTreeNode 11 72 8 [1,0,6,0,3,2,7,0,4,0] [] [] t23415 = true := by
  decide +kernel
def t23414 : CertTree := (.dual 30 [(1,p 0xa94a49554a39841ca1ce4162882),(2,p 0x54a524aaa41cc1ce5122082),(2,p 0x2a529254f1ce60e1882),(1,p 0x2a52921ce70a1082),(9,p 0x5294)] [])
theorem t23414_ok : checkTreeNode 11 72 8 [1,0,6,7,3,2,0,0,4,0] [] [] t23414 = true := by
  decide +kernel
def t23413 : CertTree := (.dual 9999 [(769,p 0x1529492aa92730939478c41862083102),(513,p 0xa94a4933c739839ca),(1282,p 0xa5284210),(4615,p 0x5294)] [])
theorem t23413_ok : checkTreeNode 11 72 8 [1,7,6,0,3,2,0,0,4,0] [] [] t23413 = true := by
  decide +kernel
def t23412 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f1883162882),(2,p 0x2a529255520e60e728d1483122082),(2,p 0x54a524a9e39cc14840e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t23412_ok : checkTreeNode 11 72 8 [1,0,6,0,3,2,0,0,4,0] [7] [] t23412 = true := by
  decide +kernel
def t23411 : CertTree := (.branch false t46865 [(2,t46866),(3,t46867),(6,t46868),(7,t46869),(9,t46870)])
theorem t23411_ok : checkTreeNode 11 72 8 [1,6,0,0,3,2,0,0,4,0] [] [] t23411 = true := by
  dsimp only [t23411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46865_ok,t46866_ok,t46867_ok,t46868_ok,t46869_ok,t46870_ok]
  decide +kernel
def t23410 : CertTree := (.branch false t46860 [(1,t46861),(2,t46862),(3,t46863),(6,t46864)])
theorem t23410_ok : checkTreeNode 11 72 8 [1,0,0,0,3,2,0,4,7,6] [] [] t23410 = true := by
  dsimp only [t23410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46860_ok,t46861_ok,t46862_ok,t46863_ok,t46864_ok]
  decide +kernel
def t23409 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29261e6962882),(2,p 0x2a525029271a5922082),(2,p 0x1529281638e1882),(1,p 0x525210840a1082)] [])
theorem t23409_ok : checkTreeNode 11 72 8 [1,0,0,0,3,2,7,4,0,6] [] [] t23409 = true := by
  decide +kernel
def t23408 : CertTree := (.dual 10003 [(755,p 0xa94941528e612728839069a3082),(188,p 0xa92940739c38a1082),(755,p 0x5494a038a1082),(189,p 0x29290a1082)] [])
theorem t23408_ok : checkTreeNode 11 72 8 [1,0,0,7,3,2,0,4,0,6] [] [] t23408 = true := by
  decide +kernel
def t23407 : CertTree := (.branch false t46855 [(1,t46856),(3,t46857),(6,t46858),(8,t46859)])
theorem t23407_ok : checkTreeNode 11 72 8 [1,0,7,0,3,2,0,4,0,6] [] [] t23407 = true := by
  dsimp only [t23407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46855_ok,t46856_ok,t46857_ok,t46858_ok,t46859_ok]
  decide +kernel
def t23406 : CertTree := (.dual 9997 [(714,p 0xa94941528e614729134618830c2),(1429,p 0x94a418c6),(1428,p 0x4a52)] [])
theorem t23406_ok : checkTreeNode 11 72 8 [1,7,0,0,3,2,0,4,0,6] [] [] t23406 = true := by
  decide +kernel
def t23405 : CertTree := (.dual 30 [(1,p 0x1529282a51cc20e51e6962882),(2,p 0x1529282a41cc1ce51a5922082),(2,p 0xa94940f1ce61638e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t23405_ok : checkTreeNode 11 72 8 [1,0,0,0,3,2,0,4,0,6] [7] [] t23405 = true := by
  decide +kernel
def t9142 : CertTree := (.branch false t23455 [(1,t23456),(3,t23457),(4,t23458),(7,t23459),(8,t23460)])
theorem t9142_ok : checkTreeNode 11 72 7 [1,0,4,0,0,2,3,0,0,6] [] [] t9142 = true := by
  dsimp only [t9142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23455_ok,t23456_ok,t23457_ok,t23458_ok,t23459_ok,t23460_ok]
  decide +kernel
def t9141 : CertTree := (.branch false t23449 [(1,t23450),(3,t23451),(4,t23452),(7,t23453),(9,t23454)])
theorem t9141_ok : checkTreeNode 11 72 7 [1,0,4,0,0,2,3,0,6,0] [] [] t9141 = true := by
  dsimp only [t9141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23449_ok,t23450_ok,t23451_ok,t23452_ok,t23453_ok,t23454_ok]
  decide +kernel
def t9140 : CertTree := (.dual 9998 [(247,p 0x2aa94940a49c4a4c44d1483162882),(185,p 0x2aa94940a49c4a4c44b1483162882),(617,p 0x2aa94940a49c4a4c44b1483122082),(247,p 0x1554a4a0524e44b1483122082),(185,p 0x1554a4a0524e3cb1483122082),(62,p 0x2a4a5214a50e1882)] [])
theorem t9140_ok : checkTreeNode 11 72 7 [1,0,4,0,0,2,3,6,0,0] [] [] t9140 = true := by
  decide +kernel
def t9139 : CertTree := (.dual 10000 [(714,p 0x2aaaa520e290614828f1c831a3082),(715,p 0x55525080e1882),(3571,p 0x5294)] [])
theorem t9139_ok : checkTreeNode 11 72 7 [1,0,4,0,6,2,3,0,0,0] [] [] t9139 = true := by
  decide +kernel
def t9138 : CertTree := (.dual 10001 [(159,p 0x2aaaa520e29061e39481ca31e3882),(952,p 0x2aaaa520e29061e394818a3122082),(1111,p 0x1525290a1082),(2857,p 0x5294)] [])
theorem t9138_ok : checkTreeNode 11 72 7 [1,0,4,6,0,2,3,0,0,0] [] [] t9138 = true := by
  decide +kernel
def t9137 : CertTree := (.dual 2 [(1,p 0x55321081a2108),(1,p 0x154c84202108)] [])
theorem t9137_ok : checkTreeNode 11 72 7 [1,6,4,0,0,2,3,0,0,0] [] [] t9137 = true := by
  decide +kernel
def t9136 : CertTree := (.dual 30 [(1,p 0x55554a41c520c44f1883162882),(2,p 0x55554a41c420c3cd1483122082),(2,p 0x2aa94840d14840e1882),(1,p 0xa94948b10840a1082),(9,p 0x5294)] [])
theorem t9136_ok : checkTreeNode 11 72 7 [1,0,4,0,0,2,3,0,0,0] [6] [] t9136 = true := by
  decide +kernel
def t9128 : CertTree := (.branch false t23424 [(1,t23425),(2,t23426),(3,t23427),(6,t23428),(7,t23429)])
theorem t9128_ok : checkTreeNode 11 72 7 [1,0,0,0,3,2,0,0,4,6] [] [] t9128 = true := by
  dsimp only [t9128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23424_ok,t23425_ok,t23426_ok,t23427_ok,t23428_ok,t23429_ok]
  decide +kernel
def t9127 : CertTree := (.branch false t23418 [(1,t23419),(2,t23420),(3,t23421),(6,t23422),(9,t23423)])
theorem t9127_ok : checkTreeNode 11 72 7 [1,0,0,0,3,2,0,6,4,0] [] [] t9127 = true := by
  dsimp only [t9127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23418_ok,t23419_ok,t23420_ok,t23421_ok,t23422_ok,t23423_ok]
  decide +kernel
def t9126 : CertTree := (.dual 9998 [(637,p 0x2a529254a41c520c29051e79a3082),(196,p 0x2a529254a41c520c29051e38e1882),(294,p 0x1529491238a1082),(834,p 0x54a52438a1082),(294,p 0x1529490a1082)] [])
theorem t9126_ok : checkTreeNode 11 72 7 [1,0,0,0,3,2,6,0,4,0] [] [] t9126 = true := by
  decide +kernel
def t9125 : CertTree := (.dual 9996 [(789,p 0x2a529255524e612728839069a3082),(527,p 0x2a52924c739c38a1082),(526,p 0x1529490a1082)] [])
theorem t9125_ok : checkTreeNode 11 72 7 [1,0,0,6,3,2,0,0,4,0] [] [] t9125 = true := by
  decide +kernel
def t9124 : CertTree := (.branch false t23412 [(1,t23413),(3,t23414),(6,t23415),(7,t23416),(9,t23417)])
theorem t9124_ok : checkTreeNode 11 72 7 [1,0,6,0,3,2,0,0,4,0] [] [] t9124 = true := by
  dsimp only [t9124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23412_ok,t23413_ok,t23414_ok,t23415_ok,t23416_ok,t23417_ok]
  decide +kernel
def t9123 : CertTree := (.advance 0 2 t23411)
theorem t9123_ok : checkTreeNode 11 72 7 [1,6,0,0,3,2,0,0,4,0] [] [] t9123 = true := by
  dsimp only [t9123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23411_ok]
  decide +kernel
def t9122 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc20e51e6962882),(2,p 0x54a524aaa41cc1ce51a5922082),(2,p 0x2a529254f1ce61638e1882),(1,p 0x54a52439ce10840a1082),(9,p 0x5294)] [])
theorem t9122_ok : checkTreeNode 11 72 7 [1,0,0,0,3,2,0,0,4,0] [6] [] t9122 = true := by
  decide +kernel
def t9121 : CertTree := (.branch false t23405 [(1,t23406),(2,t23407),(3,t23408),(6,t23409),(8,t23410)])
theorem t9121_ok : checkTreeNode 11 72 7 [1,0,0,0,3,2,0,4,0,6] [] [] t9121 = true := by
  dsimp only [t9121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23405_ok,t23406_ok,t23407_ok,t23408_ok,t23409_ok,t23410_ok]
  decide +kernel
def t9120 : CertTree := (.dual 9998 [(714,p 0x2a529229482a51cc28e52269a3082),(1429,p 0xa52838a1082)] [])
theorem t9120_ok : checkTreeNode 11 72 7 [1,0,0,0,3,2,0,4,6,0] [] [] t9120 = true := by
  decide +kernel
def t9119 : CertTree := (.dual 30 [(1,p 0x1554a4a0524e29261e6962882),(2,p 0xaaa525029271a5922082),(2,p 0x55529281638e1882),(1,p 0x2a525210840a1082),(9,p 0x5294)] [])
theorem t9119_ok : checkTreeNode 11 72 7 [1,0,0,0,3,2,6,4,0,0] [] [] t9119 = true := by
  decide +kernel
def t9118 : CertTree := (.dual 9996 [(789,p 0x2aa94941524e612728839069a3082),(527,p 0x2aa92940739c38a1082),(526,p 0x1529290a1082)] [])
theorem t9118_ok : checkTreeNode 11 72 7 [1,0,0,6,3,2,0,4,0,0] [] [] t9118 = true := by
  decide +kernel
def t9117 : CertTree := (.dual 10005 [(667,p 0x2aa94941528e61472911c831a3082),(1666,p 0x1525290a1082),(1667,p 0x2a4a52)] [])
theorem t9117_ok : checkTreeNode 11 72 7 [1,0,6,0,3,2,0,4,0,0] [] [] t9117 = true := by
  decide +kernel
def t9116 : CertTree := (.dual 9999 [(714,p 0x2aa94941528e614729134618830c2),(1429,p 0x5494a418c6),(1428,p 0x2a4a52),(2858,p 0x5294)] [])
theorem t9116_ok : checkTreeNode 11 72 7 [1,6,0,0,3,2,0,4,0,0] [] [] t9116 = true := by
  decide +kernel
def t9115 : CertTree := (.dual 30 [(1,p 0x55529282a51cc20e51e6962882),(2,p 0x55529282a41cc1ce51a5922082),(2,p 0x2aa94940f1ce61638e1882),(1,p 0x54a4a439ce10840a1082),(9,p 0x5294)] [])
theorem t9115_ok : checkTreeNode 11 72 7 [1,0,0,0,3,2,0,4,0,0] [6] [] t9115 = true := by
  decide +kernel
def t2774 : CertTree := (.branch false t9136 [(1,t9137),(3,t9138),(4,t9139),(7,t9140),(8,t9141),(9,t9142)])
theorem t2774_ok : checkTreeNode 11 72 6 [1,0,4,0,0,2,3,0,0,0] [] [] t2774 = true := by
  dsimp only [t2774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9136_ok,t9137_ok,t9138_ok,t9139_ok,t9140_ok,t9141_ok,t9142_ok]
  decide +kernel
def t2772 : CertTree := (.branch false t9122 [(1,t9123),(2,t9124),(3,t9125),(6,t9126),(7,t9127),(9,t9128)])
theorem t2772_ok : checkTreeNode 11 72 6 [1,0,0,0,3,2,0,0,4,0] [] [] t2772 = true := by
  dsimp only [t2772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9122_ok,t9123_ok,t9124_ok,t9125_ok,t9126_ok,t9127_ok,t9128_ok]
  decide +kernel
def t2771 : CertTree := (.branch false t9115 [(1,t9116),(2,t9117),(3,t9118),(6,t9119),(8,t9120),(9,t9121)])
theorem t2771_ok : checkTreeNode 11 72 6 [1,0,0,0,3,2,0,4,0,0] [] [] t2771 = true := by
  dsimp only [t2771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9115_ok,t9116_ok,t9117_ok,t9118_ok,t9119_ok,t9120_ok,t9121_ok]
  decide +kernel
def t592 : CertTree := (.dual 10001 [(500,p 0x555292814938a49889e6962882),(750,p 0x555292814938a49889a48e1882),(667,p 0x294a1238e1882),(3083,p 0x5294)] [])
theorem t592_ok : checkTreeNode 11 72 5 [1,0,0,0,0,2,3,4,0,0] [] [] t592 = true := by
  decide +kernel
def t591 : CertTree := (.dual 10000 [(476,p 0x55554a41c520c29051e79a3082),(238,p 0x55554a41c4a0c25051e68e1882),(238,p 0x5554c941c420c21051a48e1882),(477,p 0x55521081238e1882),(238,p 0x2a525210840a1082),(476,p 0x1529290a1082),(3333,p 0x5294)] [])
theorem t591_ok : checkTreeNode 11 72 5 [1,0,0,0,4,2,3,0,0,0] [] [] t591 = true := by
  decide +kernel
def t590 : CertTree := (.dual 16 [(1,p 0x55554a41c520c3c72906922082),(1,p 0x55554941c4a0c3c72906922082),(2,p 0x1525290a1082),(6,p 0x5294)] [])
theorem t590_ok : checkTreeNode 11 72 5 [1,0,0,4,0,2,3,0,0,0] [] [] t590 = true := by
  decide +kernel
def t589 : CertTree := (.advance 5 7 t2774)
theorem t589_ok : checkTreeNode 11 72 5 [1,0,4,0,0,2,3,0,0,0] [] [] t589 = true := by
  dsimp only [t589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2774_ok]
  decide +kernel
def t588 : CertTree := (.conflictDup 0 2 5 7)
theorem t588_ok : checkTreeNode 11 72 5 [1,4,0,0,0,2,3,0,0,0] [] [] t588 = true := by
  decide +kernel
def t587 : CertTree := (.dual 30 [(1,p 0xaaaa94838a41889e6962882),(2,p 0xaaaa94838841879a5922082),(2,p 0x1554a42069638e1882),(1,p 0xa94948b10840a1082),(9,p 0x5294)] [])
theorem t587_ok : checkTreeNode 11 72 5 [1,0,0,0,0,2,3,0,0,0] [4] [] t587 = true := by
  decide +kernel
def t585 : CertTree := (.advance 4 6 t2772)
theorem t585_ok : checkTreeNode 11 72 5 [1,0,0,0,3,2,0,0,4,0] [] [] t585 = true := by
  dsimp only [t585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2772_ok]
  decide +kernel
def t584 : CertTree := (.advance 4 6 t2771)
theorem t584_ok : checkTreeNode 11 72 5 [1,0,0,0,3,2,0,4,0,0] [] [] t584 = true := by
  dsimp only [t584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2771_ok]
  decide +kernel
end Pure11L72
