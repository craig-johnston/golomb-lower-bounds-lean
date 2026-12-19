import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229425 : CertTree := (.conflictDup 1 3 7 9)
theorem t229425_ok : checkTreeNode 11 72 17 [2,1,16,9,5,8,7,11,6,4] [12] [] t229425 = true := by
  decide +kernel
def t229424 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229424_ok : checkTreeNode 11 72 17 [2,1,0,9,5,8,7,11,6,4] [16,12] [] t229424 = true := by
  decide +kernel
def t227535 : CertTree := (.branch false t229424 [(2,t229425)])
theorem t227535_ok : checkTreeNode 11 72 16 [2,1,0,9,5,8,7,11,6,4] [12] [] t227535 = true := by
  dsimp only [t227535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229424_ok,t229425_ok]
  decide +kernel
def t223972 : CertTree := (.advance 5 7 t227535)
theorem t223972_ok : checkTreeNode 11 72 15 [2,1,0,9,5,8,7,11,6,4] [12] [] t223972 = true := by
  dsimp only [t223972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227535_ok]
  decide +kernel
def t215569 : CertTree := (.advance 3 5 t223972)
theorem t215569_ok : checkTreeNode 11 72 14 [2,1,0,9,5,8,7,11,6,4] [12] [] t215569 = true := by
  dsimp only [t215569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223972_ok]
  decide +kernel
def t215568 : CertTree := (.conflictDup 3 6 6 8)
theorem t215568_ok : checkTreeNode 11 72 14 [2,1,0,9,5,7,8,13,6,4] [11] [] t215568 = true := by
  decide +kernel
def t215567 : CertTree := (.conflictDup 1 3 3 5)
theorem t215567_ok : checkTreeNode 11 72 14 [2,1,13,9,5,7,8,0,6,4] [11] [] t215567 = true := by
  decide +kernel
def t215566 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t215566_ok : checkTreeNode 11 72 14 [2,1,0,9,5,7,8,0,6,4] [13,11] [] t215566 = true := by
  decide +kernel
def t198504 : CertTree := (.conflictDup 1 3 8 10)
theorem t198504_ok : checkTreeNode 11 72 13 [2,1,12,8,6,5,10,7,9,4] [] [] t198504 = true := by
  decide +kernel
def t198503 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t198503_ok : checkTreeNode 11 72 13 [2,1,0,8,6,5,10,7,9,4] [12] [] t198503 = true := by
  decide +kernel
def t198502 : CertTree := (.conflictDup 0 4 7 10)
theorem t198502_ok : checkTreeNode 11 72 13 [2,1,12,6,9,5,8,10,7,4] [] [] t198502 = true := by
  decide +kernel
def t198501 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t198501_ok : checkTreeNode 11 72 13 [2,1,0,6,9,5,8,10,7,4] [12] [] t198501 = true := by
  decide +kernel
def t198500 : CertTree := (.conflictDup 2 4 7 10)
theorem t198500_ok : checkTreeNode 11 72 13 [2,1,12,9,5,8,7,11,6,4] [] [] t198500 = true := by
  decide +kernel
def t198499 : CertTree := (.advance 4 6 t215569)
theorem t198499_ok : checkTreeNode 11 72 13 [2,1,0,9,5,8,7,11,6,4] [12] [] t198499 = true := by
  dsimp only [t198499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215569_ok]
  decide +kernel
def t198498 : CertTree := (.conflictDup 3 6 7 10)
theorem t198498_ok : checkTreeNode 11 72 13 [2,1,0,9,5,8,7,12,6,4] [11] [] t198498 = true := by
  decide +kernel
def t198497 : CertTree := (.conflictDup 0 3 5 7)
theorem t198497_ok : checkTreeNode 11 72 13 [2,1,12,9,5,8,7,0,6,4] [11] [] t198497 = true := by
  decide +kernel
def t198496 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198496_ok : checkTreeNode 11 72 13 [2,1,0,9,5,8,7,0,6,4] [12,11] [] t198496 = true := by
  decide +kernel
def t198495 : CertTree := (.branch false t215566 [(2,t215567),(7,t215568)])
theorem t198495_ok : checkTreeNode 11 72 13 [2,1,0,9,5,7,8,0,6,4] [11] [] t198495 = true := by
  dsimp only [t198495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215566_ok,t215567_ok,t215568_ok]
  decide +kernel
def t170984 : CertTree := (.branch false t198503 [(2,t198504)])
theorem t170984_ok : checkTreeNode 11 72 12 [2,1,0,8,6,5,10,7,9,4] [] [] t170984 = true := by
  dsimp only [t170984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198503_ok,t198504_ok]
  decide +kernel
def t170983 : CertTree := (.branch false t198501 [(2,t198502)])
theorem t170983_ok : checkTreeNode 11 72 12 [2,1,0,6,9,5,8,10,7,4] [] [] t170983 = true := by
  dsimp only [t170983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198501_ok,t198502_ok]
  decide +kernel
def t170982 : CertTree := (.conflictDup 3 6 6 10)
theorem t170982_ok : checkTreeNode 11 72 12 [2,1,0,9,5,11,8,7,6,4] [] [] t170982 = true := by
  decide +kernel
def t170981 : CertTree := (.conflictDup 2 5 6 10)
theorem t170981_ok : checkTreeNode 11 72 12 [2,1,11,9,5,0,8,7,6,4] [] [] t170981 = true := by
  decide +kernel
def t170980 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t170980_ok : checkTreeNode 11 72 12 [2,1,0,9,5,0,8,7,6,4] [11] [] t170980 = true := by
  decide +kernel
def t170979 : CertTree := (.branch false t198499 [(2,t198500)])
theorem t170979_ok : checkTreeNode 11 72 12 [2,1,0,9,5,8,7,11,6,4] [] [] t170979 = true := by
  dsimp only [t170979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198499_ok,t198500_ok]
  decide +kernel
def t170978 : CertTree := (.conflictDup 2 4 4 7)
theorem t170978_ok : checkTreeNode 11 72 12 [2,1,11,9,5,8,7,0,6,4] [] [] t170978 = true := by
  decide +kernel
def t170977 : CertTree := (.branch false t198496 [(2,t198497),(7,t198498)])
theorem t170977_ok : checkTreeNode 11 72 12 [2,1,0,9,5,8,7,0,6,4] [11] [] t170977 = true := by
  dsimp only [t170977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198496_ok,t198497_ok,t198498_ok]
  decide +kernel
def t170976 : CertTree := (.conflictDup 4 6 6 8)
theorem t170976_ok : checkTreeNode 11 72 12 [2,1,0,8,5,11,7,9,6,4] [] [] t170976 = true := by
  decide +kernel
def t170975 : CertTree := (.conflictDup 2 4 7 10)
theorem t170975_ok : checkTreeNode 11 72 12 [2,1,11,8,5,0,7,9,6,4] [] [] t170975 = true := by
  decide +kernel
def t170974 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t170974_ok : checkTreeNode 11 72 12 [2,1,0,8,5,0,7,9,6,4] [11] [] t170974 = true := by
  decide +kernel
def t170973 : CertTree := (.conflictDup 4 7 7 10)
theorem t170973_ok : checkTreeNode 11 72 12 [2,1,0,8,5,9,7,11,6,4] [] [] t170973 = true := by
  decide +kernel
def t170972 : CertTree := (.conflictDup 0 3 4 6)
theorem t170972_ok : checkTreeNode 11 72 12 [2,1,11,8,5,9,7,0,6,4] [] [] t170972 = true := by
  decide +kernel
def t170971 : CertTree := (.dual 9 [(1,p 0xa948389418420a2c518828c2)] [])
theorem t170971_ok : checkTreeNode 11 72 12 [2,1,0,8,5,9,7,0,6,4] [11] [] t170971 = true := by
  decide +kernel
def t170970 : CertTree := (.conflictDup 3 6 6 9)
theorem t170970_ok : checkTreeNode 11 72 12 [2,1,0,11,5,7,9,8,6,4] [] [] t170970 = true := by
  decide +kernel
def t170969 : CertTree := (.conflictDup 0 3 7 9)
theorem t170969_ok : checkTreeNode 11 72 12 [2,1,11,0,5,7,9,8,6,4] [] [] t170969 = true := by
  decide +kernel
def t170968 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t170968_ok : checkTreeNode 11 72 12 [2,1,0,0,5,7,9,8,6,4] [11] [] t170968 = true := by
  decide +kernel
def t170967 : CertTree := (.conflictDup 3 6 7 10)
theorem t170967_ok : checkTreeNode 11 72 12 [2,1,0,9,5,7,8,11,6,4] [] [] t170967 = true := by
  decide +kernel
def t170966 : CertTree := (.conflictDup 2 4 4 7)
theorem t170966_ok : checkTreeNode 11 72 12 [2,1,11,9,5,7,8,0,6,4] [] [] t170966 = true := by
  decide +kernel
def t170965 : CertTree := (.advance 4 6 t198495)
theorem t170965_ok : checkTreeNode 11 72 12 [2,1,0,9,5,7,8,0,6,4] [11] [] t170965 = true := by
  dsimp only [t170965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198495_ok]
  decide +kernel
def t170964 : CertTree := (.conflictDup 3 6 6 8)
theorem t170964_ok : checkTreeNode 11 72 12 [2,1,0,8,5,7,11,9,6,4] [] [] t170964 = true := by
  decide +kernel
def t170963 : CertTree := (.conflictDup 2 4 7 10)
theorem t170963_ok : checkTreeNode 11 72 12 [2,1,11,8,5,7,0,9,6,4] [] [] t170963 = true := by
  decide +kernel
def t170962 : CertTree := (.dual 10000 [(3333,p 0x39ce1c318818c2),(6667,p 0x39ce)] [])
theorem t170962_ok : checkTreeNode 11 72 12 [2,1,0,8,5,7,0,9,6,4] [11] [] t170962 = true := by
  decide +kernel
def t170961 : CertTree := (.conflictDup 4 7 7 10)
theorem t170961_ok : checkTreeNode 11 72 12 [2,1,0,8,5,7,9,11,6,4] [] [] t170961 = true := by
  decide +kernel
def t170960 : CertTree := (.conflictDup 1 3 4 6)
theorem t170960_ok : checkTreeNode 11 72 12 [2,1,11,8,5,7,9,0,6,4] [] [] t170960 = true := by
  decide +kernel
def t170959 : CertTree := (.dual 10000 [(3333,p 0x42101c318818c2),(6667,p 0x4210)] [])
theorem t170959_ok : checkTreeNode 11 72 12 [2,1,0,8,5,7,9,0,6,4] [11] [] t170959 = true := by
  decide +kernel
def t170958 : CertTree := (.conflictDup 3 6 6 9)
theorem t170958_ok : checkTreeNode 11 72 12 [2,1,0,7,5,11,9,8,6,4] [] [] t170958 = true := by
  decide +kernel
def t170957 : CertTree := (.conflictDup 2 4 7 10)
theorem t170957_ok : checkTreeNode 11 72 12 [2,1,11,7,5,0,9,8,6,4] [] [] t170957 = true := by
  decide +kernel
def t170956 : CertTree := (.dual 10000 [(1111,p 0x3c731431882c518828c2),(4445,p 0x318c)] [])
theorem t170956_ok : checkTreeNode 11 72 12 [2,1,0,7,5,0,9,8,6,4] [11] [] t170956 = true := by
  decide +kernel
def t170955 : CertTree := (.conflictDup 5 7 7 10)
theorem t170955_ok : checkTreeNode 11 72 12 [2,1,0,7,5,11,8,9,6,4] [] [] t170955 = true := by
  decide +kernel
def t170954 : CertTree := (.conflictDup 1 4 7 10)
theorem t170954_ok : checkTreeNode 11 72 12 [2,1,11,7,5,0,8,9,6,4] [] [] t170954 = true := by
  decide +kernel
def t170953 : CertTree := (.dual 10000 [(1111,p 0x3c731431882c518828c2),(4445,p 0x318c)] [])
theorem t170953_ok : checkTreeNode 11 72 12 [2,1,0,7,5,0,8,9,6,4] [11] [] t170953 = true := by
  decide +kernel
def t170952 : CertTree := (.conflictDup 3 6 7 10)
theorem t170952_ok : checkTreeNode 11 72 12 [2,1,0,7,5,9,8,11,6,4] [] [] t170952 = true := by
  decide +kernel
def t170951 : CertTree := (.conflictDup 0 3 4 6)
theorem t170951_ok : checkTreeNode 11 72 12 [2,1,11,7,5,9,8,0,6,4] [] [] t170951 = true := by
  decide +kernel
def t170950 : CertTree := (.dual 9 [(1,p 0x54a41c420c2c518828c2)] [])
theorem t170950_ok : checkTreeNode 11 72 12 [2,1,0,7,5,9,8,0,6,4] [11] [] t170950 = true := by
  decide +kernel
def t170949 : CertTree := (.conflictDup 5 7 7 10)
theorem t170949_ok : checkTreeNode 11 72 12 [2,1,0,7,5,8,11,9,6,4] [] [] t170949 = true := by
  decide +kernel
def t170948 : CertTree := (.conflictDup 1 4 7 10)
theorem t170948_ok : checkTreeNode 11 72 12 [2,1,11,7,5,8,0,9,6,4] [] [] t170948 = true := by
  decide +kernel
def t170947 : CertTree := (.dual 10000 [(3333,p 0x39ce1c318818c2),(6667,p 0x39ce)] [])
theorem t170947_ok : checkTreeNode 11 72 12 [2,1,0,7,5,8,0,9,6,4] [11] [] t170947 = true := by
  decide +kernel
def t170946 : CertTree := (.conflictDup 5 7 7 9)
theorem t170946_ok : checkTreeNode 11 72 12 [2,1,0,7,5,8,9,11,6,4] [] [] t170946 = true := by
  decide +kernel
def t170945 : CertTree := (.conflictDup 1 3 3 5)
theorem t170945_ok : checkTreeNode 11 72 12 [2,1,11,7,5,8,9,0,6,4] [] [] t170945 = true := by
  decide +kernel
def t170944 : CertTree := (.dual 10002 [(370,p 0x152907128308414420834618830c2),(618,p 0x54a41c420c2c518828c2),(308,p 0x4a10),(1358,p 0x4210)] [])
theorem t170944_ok : checkTreeNode 11 72 12 [2,1,0,7,5,8,9,0,6,4] [11] [] t170944 = true := by
  decide +kernel
def t135191 : CertTree := (.conflictDup 3 5 6 8)
theorem t135191_ok : checkTreeNode 11 72 11 [2,1,0,10,6,5,9,7,8,4] [] [] t135191 = true := by
  decide +kernel
def t135190 : CertTree := (.conflictDup 1 3 4 6)
theorem t135190_ok : checkTreeNode 11 72 11 [2,1,10,0,6,5,9,7,8,4] [] [] t135190 = true := by
  decide +kernel
def t135189 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t135189_ok : checkTreeNode 11 72 11 [2,1,0,0,6,5,9,7,8,4] [10] [] t135189 = true := by
  decide +kernel
def t135188 : CertTree := (.advance 4 6 t170984)
theorem t135188_ok : checkTreeNode 11 72 11 [2,1,0,8,6,5,10,7,9,4] [] [] t135188 = true := by
  dsimp only [t135188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170984_ok]
  decide +kernel
def t135187 : CertTree := (.conflictDup 0 3 8 10)
theorem t135187_ok : checkTreeNode 11 72 11 [2,1,10,8,6,5,0,7,9,4] [] [] t135187 = true := by
  decide +kernel
def t135186 : CertTree := (.dual 10006 [(556,p 0xa94730a39441c834618830c2),(1111,p 0x1e39cc1c318818c2)] [])
theorem t135186_ok : checkTreeNode 11 72 11 [2,1,0,8,6,5,0,7,9,4] [10] [] t135186 = true := by
  decide +kernel
def t135185 : CertTree := (.conflictDup 3 6 7 10)
theorem t135185_ok : checkTreeNode 11 72 11 [2,1,0,10,6,5,7,8,9,4] [] [] t135185 = true := by
  decide +kernel
def t135184 : CertTree := (.conflictDup 0 3 8 10)
theorem t135184_ok : checkTreeNode 11 72 11 [2,1,10,0,6,5,7,8,9,4] [] [] t135184 = true := by
  decide +kernel
def t135183 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t135183_ok : checkTreeNode 11 72 11 [2,1,0,0,6,5,7,8,9,4] [10] [] t135183 = true := by
  decide +kernel
def t135182 : CertTree := (.conflictDup 3 6 7 9)
theorem t135182_ok : checkTreeNode 11 72 11 [2,1,0,8,6,5,7,10,9,4] [] [] t135182 = true := by
  decide +kernel
def t135181 : CertTree := (.conflictDup 0 3 8 10)
theorem t135181_ok : checkTreeNode 11 72 11 [2,1,10,8,6,5,7,0,9,4] [] [] t135181 = true := by
  decide +kernel
def t135180 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t135180_ok : checkTreeNode 11 72 11 [2,1,0,8,6,5,7,0,9,4] [10] [] t135180 = true := by
  decide +kernel
def t135179 : CertTree := (.conflictDup 3 5 8 10)
theorem t135179_ok : checkTreeNode 11 72 11 [2,1,0,8,6,5,7,9,10,4] [] [] t135179 = true := by
  decide +kernel
def t135178 : CertTree := (.conflictDup 0 4 5 8)
theorem t135178_ok : checkTreeNode 11 72 11 [2,1,10,8,6,5,7,9,0,4] [] [] t135178 = true := by
  decide +kernel
def t135177 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135177_ok : checkTreeNode 11 72 11 [2,1,0,8,6,5,7,9,0,4] [10] [] t135177 = true := by
  decide +kernel
def t135176 : CertTree := (.conflictDup 4 7 7 10)
theorem t135176_ok : checkTreeNode 11 72 11 [2,1,0,7,6,5,10,9,8,4] [] [] t135176 = true := by
  decide +kernel
def t135175 : CertTree := (.conflictDup 2 4 7 9)
theorem t135175_ok : checkTreeNode 11 72 11 [2,1,10,7,6,5,0,9,8,4] [] [] t135175 = true := by
  decide +kernel
def t135174 : CertTree := (.dual 10006 [(556,p 0xa94730a39441c834618830c2),(1111,p 0x1e39cc1c318818c2)] [])
theorem t135174_ok : checkTreeNode 11 72 11 [2,1,0,7,6,5,0,9,8,4] [10] [] t135174 = true := by
  decide +kernel
def t135173 : CertTree := (.conflictDup 3 6 7 9)
theorem t135173_ok : checkTreeNode 11 72 11 [2,1,0,7,6,5,9,10,8,4] [] [] t135173 = true := by
  decide +kernel
def t135172 : CertTree := (.conflictDup 0 4 4 7)
theorem t135172_ok : checkTreeNode 11 72 11 [2,1,10,7,6,5,9,0,8,4] [] [] t135172 = true := by
  decide +kernel
def t135171 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t135171_ok : checkTreeNode 11 72 11 [2,1,0,7,6,5,9,0,8,4] [10] [] t135171 = true := by
  decide +kernel
def t135170 : CertTree := (.conflictDup 5 7 8 10)
theorem t135170_ok : checkTreeNode 11 72 11 [2,1,0,7,6,5,9,8,10,4] [] [] t135170 = true := by
  decide +kernel
def t135169 : CertTree := (.conflictDup 2 4 6 8)
theorem t135169_ok : checkTreeNode 11 72 11 [2,1,10,7,6,5,9,8,0,4] [] [] t135169 = true := by
  decide +kernel
def t135168 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135168_ok : checkTreeNode 11 72 11 [2,1,0,7,6,5,9,8,0,4] [10] [] t135168 = true := by
  decide +kernel
def t135167 : CertTree := (.conflictDup 4 6 7 9)
theorem t135167_ok : checkTreeNode 11 72 11 [2,1,0,6,10,5,9,8,7,4] [] [] t135167 = true := by
  decide +kernel
def t135166 : CertTree := (.conflictDup 1 3 8 10)
theorem t135166_ok : checkTreeNode 11 72 11 [2,1,10,6,0,5,9,8,7,4] [] [] t135166 = true := by
  decide +kernel
def t135165 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t135165_ok : checkTreeNode 11 72 11 [2,1,0,6,0,5,9,8,7,4] [10] [] t135165 = true := by
  decide +kernel
def t135164 : CertTree := (.conflictDup 3 5 7 9)
theorem t135164_ok : checkTreeNode 11 72 11 [2,1,0,6,10,5,8,9,7,4] [] [] t135164 = true := by
  decide +kernel
def t135163 : CertTree := (.conflictDup 1 3 8 10)
theorem t135163_ok : checkTreeNode 11 72 11 [2,1,10,6,0,5,8,9,7,4] [] [] t135163 = true := by
  decide +kernel
def t135162 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t135162_ok : checkTreeNode 11 72 11 [2,1,0,6,0,5,8,9,7,4] [10] [] t135162 = true := by
  decide +kernel
def t135161 : CertTree := (.advance 8 10 t170983)
theorem t135161_ok : checkTreeNode 11 72 11 [2,1,0,6,9,5,8,10,7,4] [] [] t135161 = true := by
  dsimp only [t135161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170983_ok]
  decide +kernel
def t135160 : CertTree := (.conflictDup 1 3 8 10)
theorem t135160_ok : checkTreeNode 11 72 11 [2,1,10,6,9,5,8,0,7,4] [] [] t135160 = true := by
  decide +kernel
def t135159 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t135159_ok : checkTreeNode 11 72 11 [2,1,0,6,9,5,8,0,7,4] [10] [] t135159 = true := by
  decide +kernel
def t135158 : CertTree := (.conflictDup 3 6 6 8)
theorem t135158_ok : checkTreeNode 11 72 11 [2,1,0,6,8,5,10,9,7,4] [] [] t135158 = true := by
  decide +kernel
def t135157 : CertTree := (.conflictDup 1 3 8 10)
theorem t135157_ok : checkTreeNode 11 72 11 [2,1,10,6,8,5,0,9,7,4] [] [] t135157 = true := by
  decide +kernel
def t135156 : CertTree := (.dual 6 [(1,p 0x4c839839ca24418820c2)] [])
theorem t135156_ok : checkTreeNode 11 72 11 [2,1,0,6,8,5,0,9,7,4] [10] [] t135156 = true := by
  decide +kernel
def t135155 : CertTree := (.conflictDup 4 6 7 9)
theorem t135155_ok : checkTreeNode 11 72 11 [2,1,0,6,10,5,9,7,8,4] [] [] t135155 = true := by
  decide +kernel
def t135154 : CertTree := (.conflictDup 0 4 7 10)
theorem t135154_ok : checkTreeNode 11 72 11 [2,1,10,6,0,5,9,7,8,4] [] [] t135154 = true := by
  decide +kernel
def t135153 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135153_ok : checkTreeNode 11 72 11 [2,1,0,6,0,5,9,7,8,4] [10] [] t135153 = true := by
  decide +kernel
def t135152 : CertTree := (.conflictDup 3 6 7 10)
theorem t135152_ok : checkTreeNode 11 72 11 [2,1,0,6,10,5,7,8,9,4] [] [] t135152 = true := by
  decide +kernel
def t135151 : CertTree := (.conflictDup 0 3 8 10)
theorem t135151_ok : checkTreeNode 11 72 11 [2,1,10,6,0,5,7,8,9,4] [] [] t135151 = true := by
  decide +kernel
def t135150 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135150_ok : checkTreeNode 11 72 11 [2,1,0,6,0,5,7,8,9,4] [10] [] t135150 = true := by
  decide +kernel
def t135149 : CertTree := (.conflictDup 3 5 8 10)
theorem t135149_ok : checkTreeNode 11 72 11 [2,1,0,6,8,5,7,9,10,4] [] [] t135149 = true := by
  decide +kernel
def t135148 : CertTree := (.conflictDup 2 4 6 8)
theorem t135148_ok : checkTreeNode 11 72 11 [2,1,10,6,8,5,7,9,0,4] [] [] t135148 = true := by
  decide +kernel
def t135147 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135147_ok : checkTreeNode 11 72 11 [2,1,0,6,8,5,7,9,0,4] [10] [] t135147 = true := by
  decide +kernel
def t135146 : CertTree := (.conflictDup 5 7 8 10)
theorem t135146_ok : checkTreeNode 11 72 11 [2,1,0,6,7,5,9,8,10,4] [] [] t135146 = true := by
  decide +kernel
def t135145 : CertTree := (.conflictDup 1 4 6 8)
theorem t135145_ok : checkTreeNode 11 72 11 [2,1,10,6,7,5,9,8,0,4] [] [] t135145 = true := by
  decide +kernel
def t135144 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t135144_ok : checkTreeNode 11 72 11 [2,1,0,6,7,5,9,8,0,4] [10] [] t135144 = true := by
  decide +kernel
def t135143 : CertTree := (.branch false t170980 [(2,t170981),(5,t170982)])
theorem t135143_ok : checkTreeNode 11 72 11 [2,1,0,9,5,0,8,7,6,4] [] [] t135143 = true := by
  dsimp only [t135143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170980_ok,t170981_ok,t170982_ok]
  decide +kernel
def t135142 : CertTree := (.branch false t170977 [(2,t170978),(7,t170979)])
theorem t135142_ok : checkTreeNode 11 72 11 [2,1,0,9,5,8,7,0,6,4] [] [] t135142 = true := by
  dsimp only [t135142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170977_ok,t170978_ok,t170979_ok]
  decide +kernel
def t135141 : CertTree := (.branch false t170974 [(2,t170975),(5,t170976)])
theorem t135141_ok : checkTreeNode 11 72 11 [2,1,0,8,5,0,7,9,6,4] [] [] t135141 = true := by
  dsimp only [t135141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170974_ok,t170975_ok,t170976_ok]
  decide +kernel
def t135140 : CertTree := (.branch false t170971 [(2,t170972),(7,t170973)])
theorem t135140_ok : checkTreeNode 11 72 11 [2,1,0,8,5,9,7,0,6,4] [] [] t135140 = true := by
  dsimp only [t135140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170971_ok,t170972_ok,t170973_ok]
  decide +kernel
def t135139 : CertTree := (.branch false t170968 [(2,t170969),(3,t170970)])
theorem t135139_ok : checkTreeNode 11 72 11 [2,1,0,0,5,7,9,8,6,4] [] [] t135139 = true := by
  dsimp only [t135139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170968_ok,t170969_ok,t170970_ok]
  decide +kernel
def t135138 : CertTree := (.branch false t170965 [(2,t170966),(7,t170967)])
theorem t135138_ok : checkTreeNode 11 72 11 [2,1,0,9,5,7,8,0,6,4] [] [] t135138 = true := by
  dsimp only [t135138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170965_ok,t170966_ok,t170967_ok]
  decide +kernel
def t135137 : CertTree := (.branch false t170962 [(2,t170963),(6,t170964)])
theorem t135137_ok : checkTreeNode 11 72 11 [2,1,0,8,5,7,0,9,6,4] [] [] t135137 = true := by
  dsimp only [t135137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170962_ok,t170963_ok,t170964_ok]
  decide +kernel
def t135136 : CertTree := (.branch false t170959 [(2,t170960),(7,t170961)])
theorem t135136_ok : checkTreeNode 11 72 11 [2,1,0,8,5,7,9,0,6,4] [] [] t135136 = true := by
  dsimp only [t135136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170959_ok,t170960_ok,t170961_ok]
  decide +kernel
def t135135 : CertTree := (.branch false t170956 [(2,t170957),(5,t170958)])
theorem t135135_ok : checkTreeNode 11 72 11 [2,1,0,7,5,0,9,8,6,4] [] [] t135135 = true := by
  dsimp only [t135135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170956_ok,t170957_ok,t170958_ok]
  decide +kernel
def t135134 : CertTree := (.branch false t170953 [(2,t170954),(5,t170955)])
theorem t135134_ok : checkTreeNode 11 72 11 [2,1,0,7,5,0,8,9,6,4] [] [] t135134 = true := by
  dsimp only [t135134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170953_ok,t170954_ok,t170955_ok]
  decide +kernel
def t135133 : CertTree := (.branch false t170950 [(2,t170951),(7,t170952)])
theorem t135133_ok : checkTreeNode 11 72 11 [2,1,0,7,5,9,8,0,6,4] [] [] t135133 = true := by
  dsimp only [t135133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170950_ok,t170951_ok,t170952_ok]
  decide +kernel
def t135132 : CertTree := (.branch false t170947 [(2,t170948),(6,t170949)])
theorem t135132_ok : checkTreeNode 11 72 11 [2,1,0,7,5,8,0,9,6,4] [] [] t135132 = true := by
  dsimp only [t135132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170947_ok,t170948_ok,t170949_ok]
  decide +kernel
def t135131 : CertTree := (.branch false t170944 [(2,t170945),(7,t170946)])
theorem t135131_ok : checkTreeNode 11 72 11 [2,1,0,7,5,8,9,0,6,4] [] [] t135131 = true := by
  dsimp only [t135131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170944_ok,t170945_ok,t170946_ok]
  decide +kernel
def t96261 : CertTree := (.branch false t135189 [(2,t135190),(3,t135191)])
theorem t96261_ok : checkTreeNode 11 72 10 [2,1,0,0,6,5,9,7,8,4] [] [] t96261 = true := by
  dsimp only [t96261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135189_ok,t135190_ok,t135191_ok]
  decide +kernel
def t96260 : CertTree := (.conflictDup 3 5 7 9)
theorem t96260_ok : checkTreeNode 11 72 10 [2,1,0,9,6,5,0,7,8,4] [] [] t96260 = true := by
  decide +kernel
def t96259 : CertTree := (.conflictDup 0 3 8 10)
theorem t96259_ok : checkTreeNode 11 72 10 [2,1,9,0,6,5,0,7,8,4] [] [] t96259 = true := by
  decide +kernel
def t96258 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t96258_ok : checkTreeNode 11 72 10 [2,1,0,0,6,5,0,7,8,4] [9] [] t96258 = true := by
  decide +kernel
def t96257 : CertTree := (.conflictDup 5 7 8 10)
theorem t96257_ok : checkTreeNode 11 72 10 [2,1,0,0,6,5,8,7,9,4] [] [] t96257 = true := by
  decide +kernel
def t96256 : CertTree := (.conflictDup 3 5 6 8)
theorem t96256_ok : checkTreeNode 11 72 10 [2,1,0,9,6,5,8,7,0,4] [] [] t96256 = true := by
  decide +kernel
def t96255 : CertTree := (.dual 1 [(1,p 0x94a42108)] [])
theorem t96255_ok : checkTreeNode 11 72 10 [2,1,9,0,6,5,8,7,0,4] [] [] t96255 = true := by
  decide +kernel
def t96254 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t96254_ok : checkTreeNode 11 72 10 [2,1,0,0,6,5,8,7,0,4] [9] [] t96254 = true := by
  decide +kernel
def t96253 : CertTree := (.branch false t135186 [(2,t135187),(6,t135188)])
theorem t96253_ok : checkTreeNode 11 72 10 [2,1,0,8,6,5,0,7,9,4] [] [] t96253 = true := by
  dsimp only [t96253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135186_ok,t135187_ok,t135188_ok]
  decide +kernel
def t96252 : CertTree := (.conflictDup 3 5 5 7)
theorem t96252_ok : checkTreeNode 11 72 10 [2,1,0,8,6,5,9,7,0,4] [] [] t96252 = true := by
  decide +kernel
def t96251 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t96251_ok : checkTreeNode 11 72 10 [2,1,9,8,6,5,0,7,0,4] [] [] t96251 = true := by
  decide +kernel
def t96250 : CertTree := (.dual 5001 [(242,p 0x54a4a0a94730a39441c834618830c2),(484,p 0x1529282239cc24318818c2),(161,p 0xa94940739c18c6)] [])
theorem t96250_ok : checkTreeNode 11 72 10 [2,1,0,8,6,5,0,7,0,4] [9] [] t96250 = true := by
  decide +kernel
def t96249 : CertTree := (.branch false t135183 [(2,t135184),(3,t135185)])
theorem t96249_ok : checkTreeNode 11 72 10 [2,1,0,0,6,5,7,8,9,4] [] [] t96249 = true := by
  dsimp only [t96249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135183_ok,t135184_ok,t135185_ok]
  decide +kernel
def t96248 : CertTree := (.conflictDup 3 5 6 8)
theorem t96248_ok : checkTreeNode 11 72 10 [2,1,0,9,6,5,7,8,0,4] [] [] t96248 = true := by
  decide +kernel
def t96247 : CertTree := (.conflictDup 0 3 5 7)
theorem t96247_ok : checkTreeNode 11 72 10 [2,1,9,0,6,5,7,8,0,4] [] [] t96247 = true := by
  decide +kernel
def t96246 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t96246_ok : checkTreeNode 11 72 10 [2,1,0,0,6,5,7,8,0,4] [9] [] t96246 = true := by
  decide +kernel
def t96245 : CertTree := (.branch false t135180 [(2,t135181),(7,t135182)])
theorem t96245_ok : checkTreeNode 11 72 10 [2,1,0,8,6,5,7,0,9,4] [] [] t96245 = true := by
  dsimp only [t96245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135180_ok,t135181_ok,t135182_ok]
  decide +kernel
def t96244 : CertTree := (.branch false t135177 [(2,t135178),(8,t135179)])
theorem t96244_ok : checkTreeNode 11 72 10 [2,1,0,8,6,5,7,9,0,4] [] [] t96244 = true := by
  dsimp only [t96244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135177_ok,t135178_ok,t135179_ok]
  decide +kernel
def t96243 : CertTree := (.conflictDup 0 3 5 7)
theorem t96243_ok : checkTreeNode 11 72 10 [2,1,9,8,6,5,7,0,0,4] [] [] t96243 = true := by
  decide +kernel
def t96242 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t96242_ok : checkTreeNode 11 72 10 [2,1,0,8,6,5,7,0,0,4] [9] [] t96242 = true := by
  decide +kernel
def t96241 : CertTree := (.branch false t135174 [(2,t135175),(6,t135176)])
theorem t96241_ok : checkTreeNode 11 72 10 [2,1,0,7,6,5,0,9,8,4] [] [] t96241 = true := by
  dsimp only [t96241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135174_ok,t135175_ok,t135176_ok]
  decide +kernel
def t96240 : CertTree := (.branch false t135171 [(2,t135172),(7,t135173)])
theorem t96240_ok : checkTreeNode 11 72 10 [2,1,0,7,6,5,9,0,8,4] [] [] t96240 = true := by
  dsimp only [t96240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135171_ok,t135172_ok,t135173_ok]
  decide +kernel
def t96239 : CertTree := (.conflictDup 0 3 8 10)
theorem t96239_ok : checkTreeNode 11 72 10 [2,1,9,7,6,5,0,0,8,4] [] [] t96239 = true := by
  decide +kernel
def t96238 : CertTree := (.dual 10000 [(769,p 0x2aa94730839439c834518828c2),(385,p 0x1544739839ca24418820c2)] [])
theorem t96238_ok : checkTreeNode 11 72 10 [2,1,0,7,6,5,0,0,8,4] [9] [] t96238 = true := by
  decide +kernel
def t96237 : CertTree := (.conflictDup 3 5 8 10)
theorem t96237_ok : checkTreeNode 11 72 10 [2,1,0,7,6,5,0,8,9,4] [] [] t96237 = true := by
  decide +kernel
def t96236 : CertTree := (.branch false t135168 [(2,t135169),(8,t135170)])
theorem t96236_ok : checkTreeNode 11 72 10 [2,1,0,7,6,5,9,8,0,4] [] [] t96236 = true := by
  dsimp only [t96236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135168_ok,t135169_ok,t135170_ok]
  decide +kernel
def t96235 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t96235_ok : checkTreeNode 11 72 10 [2,1,9,7,6,5,0,8,0,4] [] [] t96235 = true := by
  decide +kernel
def t96234 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t96234_ok : checkTreeNode 11 72 10 [2,1,0,7,6,5,0,8,0,4] [9] [] t96234 = true := by
  decide +kernel
def t96233 : CertTree := (.branch false t135165 [(2,t135166),(4,t135167)])
theorem t96233_ok : checkTreeNode 11 72 10 [2,1,0,6,0,5,9,8,7,4] [] [] t96233 = true := by
  dsimp only [t96233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135165_ok,t135166_ok,t135167_ok]
  decide +kernel
def t96232 : CertTree := (.conflictDup 3 5 7 9)
theorem t96232_ok : checkTreeNode 11 72 10 [2,1,0,6,9,5,0,8,7,4] [] [] t96232 = true := by
  decide +kernel
def t96231 : CertTree := (.conflictDup 2 4 7 9)
theorem t96231_ok : checkTreeNode 11 72 10 [2,1,9,6,0,5,0,8,7,4] [] [] t96231 = true := by
  decide +kernel
def t96230 : CertTree := (.dual 10002 [(1667,p 0x131ce61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t96230_ok : checkTreeNode 11 72 10 [2,1,0,6,0,5,0,8,7,4] [9] [] t96230 = true := by
  decide +kernel
def t96229 : CertTree := (.branch false t135162 [(2,t135163),(4,t135164)])
theorem t96229_ok : checkTreeNode 11 72 10 [2,1,0,6,0,5,8,9,7,4] [] [] t96229 = true := by
  dsimp only [t96229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135162_ok,t135163_ok,t135164_ok]
  decide +kernel
def t96228 : CertTree := (.branch false t135159 [(2,t135160),(7,t135161)])
theorem t96228_ok : checkTreeNode 11 72 10 [2,1,0,6,9,5,8,0,7,4] [] [] t96228 = true := by
  dsimp only [t96228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135159_ok,t135160_ok,t135161_ok]
  decide +kernel
def t96227 : CertTree := (.dual 2 [(2,p 0x8420294a)] [])
theorem t96227_ok : checkTreeNode 11 72 10 [2,1,9,6,0,5,8,0,7,4] [] [] t96227 = true := by
  decide +kernel
def t96226 : CertTree := (.dual 7 [(1,p 0x2a520e21061e39482c418820c2)] [])
theorem t96226_ok : checkTreeNode 11 72 10 [2,1,0,6,0,5,8,0,7,4] [9] [] t96226 = true := by
  decide +kernel
def t96225 : CertTree := (.branch false t135156 [(2,t135157),(6,t135158)])
theorem t96225_ok : checkTreeNode 11 72 10 [2,1,0,6,8,5,0,9,7,4] [] [] t96225 = true := by
  dsimp only [t96225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135156_ok,t135157_ok,t135158_ok]
  decide +kernel
def t96224 : CertTree := (.conflictDup 3 5 5 7)
theorem t96224_ok : checkTreeNode 11 72 10 [2,1,0,6,8,5,9,0,7,4] [] [] t96224 = true := by
  decide +kernel
def t96223 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t96223_ok : checkTreeNode 11 72 10 [2,1,9,6,8,5,0,0,7,4] [] [] t96223 = true := by
  decide +kernel
def t96222 : CertTree := (.dual 10000 [(769,p 0x2aa94730839439c834518828c2),(385,p 0x1544739839ca24418820c2)] [])
theorem t96222_ok : checkTreeNode 11 72 10 [2,1,0,6,8,5,0,0,7,4] [9] [] t96222 = true := by
  decide +kernel
def t96221 : CertTree := (.branch false t135153 [(2,t135154),(4,t135155)])
theorem t96221_ok : checkTreeNode 11 72 10 [2,1,0,6,0,5,9,7,8,4] [] [] t96221 = true := by
  dsimp only [t96221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135153_ok,t135154_ok,t135155_ok]
  decide +kernel
def t96220 : CertTree := (.conflictDup 3 5 7 9)
theorem t96220_ok : checkTreeNode 11 72 10 [2,1,0,6,9,5,0,7,8,4] [] [] t96220 = true := by
  decide +kernel
def t96219 : CertTree := (.conflictDup 0 3 8 10)
theorem t96219_ok : checkTreeNode 11 72 10 [2,1,9,6,0,5,0,7,8,4] [] [] t96219 = true := by
  decide +kernel
def t96218 : CertTree := (.dual 10002 [(1667,p 0x1520e61a314824418820c2),(3333,p 0x294a)] [])
theorem t96218_ok : checkTreeNode 11 72 10 [2,1,0,6,0,5,0,7,8,4] [9] [] t96218 = true := by
  decide +kernel
def t96217 : CertTree := (.conflictDup 5 7 8 10)
theorem t96217_ok : checkTreeNode 11 72 10 [2,1,0,6,0,5,8,7,9,4] [] [] t96217 = true := by
  decide +kernel
def t96216 : CertTree := (.conflictDup 3 5 6 8)
theorem t96216_ok : checkTreeNode 11 72 10 [2,1,0,6,9,5,8,7,0,4] [] [] t96216 = true := by
  decide +kernel
def t96215 : CertTree := (.conflictDup 2 4 6 8)
theorem t96215_ok : checkTreeNode 11 72 10 [2,1,9,6,0,5,8,7,0,4] [] [] t96215 = true := by
  decide +kernel
def t96214 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t96214_ok : checkTreeNode 11 72 10 [2,1,0,6,0,5,8,7,0,4] [9] [] t96214 = true := by
  decide +kernel
def t96213 : CertTree := (.conflictDup 4 6 8 10)
theorem t96213_ok : checkTreeNode 11 72 10 [2,1,0,6,8,5,0,7,9,4] [] [] t96213 = true := by
  decide +kernel
def t96212 : CertTree := (.conflictDup 3 5 5 7)
theorem t96212_ok : checkTreeNode 11 72 10 [2,1,0,6,8,5,9,7,0,4] [] [] t96212 = true := by
  decide +kernel
def t96211 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t96211_ok : checkTreeNode 11 72 10 [2,1,9,6,8,5,0,7,0,4] [] [] t96211 = true := by
  decide +kernel
def t96210 : CertTree := (.dual 5001 [(242,p 0x54a4a0a94730a39441c834618830c2),(484,p 0x1529282239cc24318818c2),(161,p 0xa94940739c18c6)] [])
theorem t96210_ok : checkTreeNode 11 72 10 [2,1,0,6,8,5,0,7,0,4] [9] [] t96210 = true := by
  decide +kernel
def t96209 : CertTree := (.branch false t135150 [(2,t135151),(4,t135152)])
theorem t96209_ok : checkTreeNode 11 72 10 [2,1,0,6,0,5,7,8,9,4] [] [] t96209 = true := by
  dsimp only [t96209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135150_ok,t135151_ok,t135152_ok]
  decide +kernel
def t96208 : CertTree := (.conflictDup 3 5 6 8)
theorem t96208_ok : checkTreeNode 11 72 10 [2,1,0,6,9,5,7,8,0,4] [] [] t96208 = true := by
  decide +kernel
def t96207 : CertTree := (.conflictDup 2 4 6 8)
theorem t96207_ok : checkTreeNode 11 72 10 [2,1,9,6,0,5,7,8,0,4] [] [] t96207 = true := by
  decide +kernel
def t96206 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t96206_ok : checkTreeNode 11 72 10 [2,1,0,6,0,5,7,8,0,4] [9] [] t96206 = true := by
  decide +kernel
def t96205 : CertTree := (.conflictDup 4 6 8 10)
theorem t96205_ok : checkTreeNode 11 72 10 [2,1,0,6,8,5,7,0,9,4] [] [] t96205 = true := by
  decide +kernel
def t96204 : CertTree := (.branch false t135147 [(2,t135148),(8,t135149)])
theorem t96204_ok : checkTreeNode 11 72 10 [2,1,0,6,8,5,7,9,0,4] [] [] t96204 = true := by
  dsimp only [t96204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135147_ok,t135148_ok,t135149_ok]
  decide +kernel
def t96203 : CertTree := (.conflictDup 0 3 5 7)
theorem t96203_ok : checkTreeNode 11 72 10 [2,1,9,6,8,5,7,0,0,4] [] [] t96203 = true := by
  decide +kernel
def t96202 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t96202_ok : checkTreeNode 11 72 10 [2,1,0,6,8,5,7,0,0,4] [9] [] t96202 = true := by
  decide +kernel
def t96201 : CertTree := (.conflictDup 3 5 8 10)
theorem t96201_ok : checkTreeNode 11 72 10 [2,1,0,6,7,5,0,8,9,4] [] [] t96201 = true := by
  decide +kernel
def t96200 : CertTree := (.branch false t135144 [(2,t135145),(8,t135146)])
theorem t96200_ok : checkTreeNode 11 72 10 [2,1,0,6,7,5,9,8,0,4] [] [] t96200 = true := by
  dsimp only [t96200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135144_ok,t135145_ok,t135146_ok]
  decide +kernel
def t96199 : CertTree := (.conflictDup 0 3 4 6)
theorem t96199_ok : checkTreeNode 11 72 10 [2,1,9,6,7,5,0,8,0,4] [] [] t96199 = true := by
  decide +kernel
def t96198 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t96198_ok : checkTreeNode 11 72 10 [2,1,0,6,7,5,0,8,0,4] [9] [] t96198 = true := by
  decide +kernel
def t96197 : CertTree := (.conflictDup 5 7 7 10)
theorem t96197_ok : checkTreeNode 11 72 10 [2,1,0,0,5,9,8,7,6,4] [] [] t96197 = true := by
  decide +kernel
def t96196 : CertTree := (.advance 8 10 t135143)
theorem t96196_ok : checkTreeNode 11 72 10 [2,1,0,9,5,0,8,7,6,4] [] [] t96196 = true := by
  dsimp only [t96196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135143_ok]
  decide +kernel
def t96195 : CertTree := (.conflictDup 1 3 8 10)
theorem t96195_ok : checkTreeNode 11 72 10 [2,1,9,0,5,0,8,7,6,4] [] [] t96195 = true := by
  decide +kernel
def t96194 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t96194_ok : checkTreeNode 11 72 10 [2,1,0,0,5,0,8,7,6,4] [9] [] t96194 = true := by
  decide +kernel
def t96193 : CertTree := (.conflictDup 4 6 7 9)
theorem t96193_ok : checkTreeNode 11 72 10 [2,1,0,0,5,9,7,8,6,4] [] [] t96193 = true := by
  decide +kernel
def t96192 : CertTree := (.conflictDup 3 5 7 9)
theorem t96192_ok : checkTreeNode 11 72 10 [2,1,0,9,5,0,7,8,6,4] [] [] t96192 = true := by
  decide +kernel
def t96191 : CertTree := (.conflictDup 1 3 8 10)
theorem t96191_ok : checkTreeNode 11 72 10 [2,1,9,0,5,0,7,8,6,4] [] [] t96191 = true := by
  decide +kernel
def t96190 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t96190_ok : checkTreeNode 11 72 10 [2,1,0,0,5,0,7,8,6,4] [9] [] t96190 = true := by
  decide +kernel
def t96189 : CertTree := (.conflictDup 5 7 7 9)
theorem t96189_ok : checkTreeNode 11 72 10 [2,1,0,0,5,8,7,9,6,4] [] [] t96189 = true := by
  decide +kernel
def t96188 : CertTree := (.advance 8 10 t135142)
theorem t96188_ok : checkTreeNode 11 72 10 [2,1,0,9,5,8,7,0,6,4] [] [] t96188 = true := by
  dsimp only [t96188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135142_ok]
  decide +kernel
def t96187 : CertTree := (.conflictDup 1 3 8 10)
theorem t96187_ok : checkTreeNode 11 72 10 [2,1,9,0,5,8,7,0,6,4] [] [] t96187 = true := by
  decide +kernel
def t96186 : CertTree := (.dual 10000 [(2222,p 0xa90838b1c318818c2),(1111,p 0x10840b1c318818c2),(3334,p 0x2108)] [])
theorem t96186_ok : checkTreeNode 11 72 10 [2,1,0,0,5,8,7,0,6,4] [9] [] t96186 = true := by
  decide +kernel
def t96185 : CertTree := (.advance 8 10 t135141)
theorem t96185_ok : checkTreeNode 11 72 10 [2,1,0,8,5,0,7,9,6,4] [] [] t96185 = true := by
  dsimp only [t96185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135141_ok]
  decide +kernel
def t96184 : CertTree := (.advance 8 10 t135140)
theorem t96184_ok : checkTreeNode 11 72 10 [2,1,0,8,5,9,7,0,6,4] [] [] t96184 = true := by
  dsimp only [t96184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135140_ok]
  decide +kernel
def t96183 : CertTree := (.conflictDup 1 3 8 10)
theorem t96183_ok : checkTreeNode 11 72 10 [2,1,9,8,5,0,7,0,6,4] [] [] t96183 = true := by
  decide +kernel
def t96182 : CertTree := (.dual 9 [(1,p 0x2a520e44831439882c518828c2),(1,p 0x8420318c)] [])
theorem t96182_ok : checkTreeNode 11 72 10 [2,1,0,8,5,0,7,0,6,4] [9] [] t96182 = true := by
  decide +kernel
def t96181 : CertTree := (.advance 8 10 t135139)
theorem t96181_ok : checkTreeNode 11 72 10 [2,1,0,0,5,7,9,8,6,4] [] [] t96181 = true := by
  dsimp only [t96181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135139_ok]
  decide +kernel
def t96180 : CertTree := (.conflictDup 3 5 7 9)
theorem t96180_ok : checkTreeNode 11 72 10 [2,1,0,9,5,7,0,8,6,4] [] [] t96180 = true := by
  decide +kernel
def t96179 : CertTree := (.conflictDup 1 3 8 10)
theorem t96179_ok : checkTreeNode 11 72 10 [2,1,9,0,5,7,0,8,6,4] [] [] t96179 = true := by
  decide +kernel
def t96178 : CertTree := (.dual 9 [(1,p 0x890730b1c318818c2),(1,p 0x78e730b1c318818c2),(1,p 0x78e73091c318818c2),(1,p 0x739c2108)] [])
theorem t96178_ok : checkTreeNode 11 72 10 [2,1,0,0,5,7,0,8,6,4] [9] [] t96178 = true := by
  decide +kernel
def t96177 : CertTree := (.conflictDup 5 7 7 9)
theorem t96177_ok : checkTreeNode 11 72 10 [2,1,0,0,5,7,8,9,6,4] [] [] t96177 = true := by
  decide +kernel
def t96176 : CertTree := (.advance 8 10 t135138)
theorem t96176_ok : checkTreeNode 11 72 10 [2,1,0,9,5,7,8,0,6,4] [] [] t96176 = true := by
  dsimp only [t96176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135138_ok]
  decide +kernel
def t96175 : CertTree := (.conflictDup 1 3 8 10)
theorem t96175_ok : checkTreeNode 11 72 10 [2,1,9,0,5,7,8,0,6,4] [] [] t96175 = true := by
  decide +kernel
def t96174 : CertTree := (.dual 10000 [(2222,p 0xa90838b1c318818c2),(1111,p 0x10840b1c318818c2),(3334,p 0x2108)] [])
theorem t96174_ok : checkTreeNode 11 72 10 [2,1,0,0,5,7,8,0,6,4] [9] [] t96174 = true := by
  decide +kernel
def t96173 : CertTree := (.advance 8 10 t135137)
theorem t96173_ok : checkTreeNode 11 72 10 [2,1,0,8,5,7,0,9,6,4] [] [] t96173 = true := by
  dsimp only [t96173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135137_ok]
  decide +kernel
def t96172 : CertTree := (.advance 8 10 t135136)
theorem t96172_ok : checkTreeNode 11 72 10 [2,1,0,8,5,7,9,0,6,4] [] [] t96172 = true := by
  dsimp only [t96172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135136_ok]
  decide +kernel
def t96171 : CertTree := (.conflictDup 1 3 8 10)
theorem t96171_ok : checkTreeNode 11 72 10 [2,1,9,8,5,7,0,0,6,4] [] [] t96171 = true := by
  decide +kernel
def t96170 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t96170_ok : checkTreeNode 11 72 10 [2,1,0,8,5,7,0,0,6,4] [9] [] t96170 = true := by
  decide +kernel
def t96169 : CertTree := (.advance 8 10 t135135)
theorem t96169_ok : checkTreeNode 11 72 10 [2,1,0,7,5,0,9,8,6,4] [] [] t96169 = true := by
  dsimp only [t96169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135135_ok]
  decide +kernel
def t96168 : CertTree := (.conflictDup 4 6 7 9)
theorem t96168_ok : checkTreeNode 11 72 10 [2,1,0,7,5,9,0,8,6,4] [] [] t96168 = true := by
  decide +kernel
def t96167 : CertTree := (.conflictDup 1 3 8 10)
theorem t96167_ok : checkTreeNode 11 72 10 [2,1,9,7,5,0,0,8,6,4] [] [] t96167 = true := by
  decide +kernel
def t96166 : CertTree := (.dual 1 [(1,p 0x3c631818c6)] [])
theorem t96166_ok : checkTreeNode 11 72 10 [2,1,0,7,5,0,0,8,6,4] [9] [] t96166 = true := by
  decide +kernel
def t96165 : CertTree := (.advance 8 10 t135134)
theorem t96165_ok : checkTreeNode 11 72 10 [2,1,0,7,5,0,8,9,6,4] [] [] t96165 = true := by
  dsimp only [t96165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135134_ok]
  decide +kernel
def t96164 : CertTree := (.advance 8 10 t135133)
theorem t96164_ok : checkTreeNode 11 72 10 [2,1,0,7,5,9,8,0,6,4] [] [] t96164 = true := by
  dsimp only [t96164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135133_ok]
  decide +kernel
def t96163 : CertTree := (.conflictDup 1 3 8 10)
theorem t96163_ok : checkTreeNode 11 72 10 [2,1,9,7,5,0,8,0,6,4] [] [] t96163 = true := by
  decide +kernel
def t96162 : CertTree := (.dual 9 [(1,p 0x2a520e44831439882c518828c2),(1,p 0x8420318c)] [])
theorem t96162_ok : checkTreeNode 11 72 10 [2,1,0,7,5,0,8,0,6,4] [9] [] t96162 = true := by
  decide +kernel
def t96161 : CertTree := (.advance 8 10 t135132)
theorem t96161_ok : checkTreeNode 11 72 10 [2,1,0,7,5,8,0,9,6,4] [] [] t96161 = true := by
  dsimp only [t96161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135132_ok]
  decide +kernel
def t96160 : CertTree := (.advance 8 10 t135131)
theorem t96160_ok : checkTreeNode 11 72 10 [2,1,0,7,5,8,9,0,6,4] [] [] t96160 = true := by
  dsimp only [t96160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135131_ok]
  decide +kernel
def t96159 : CertTree := (.conflictDup 1 3 8 10)
theorem t96159_ok : checkTreeNode 11 72 10 [2,1,9,7,5,8,0,0,6,4] [] [] t96159 = true := by
  decide +kernel
def t96158 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t96158_ok : checkTreeNode 11 72 10 [2,1,0,7,5,8,0,0,6,4] [9] [] t96158 = true := by
  decide +kernel
def t58808 : CertTree := (.branch false t96258 [(2,t96259),(3,t96260),(6,t96261)])
theorem t58808_ok : checkTreeNode 11 72 9 [2,1,0,0,6,5,0,7,8,4] [] [] t58808 = true := by
  dsimp only [t58808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96258_ok,t96259_ok,t96260_ok,t96261_ok]
  decide +kernel
def t58807 : CertTree := (.branch false t96254 [(2,t96255),(3,t96256),(8,t96257)])
theorem t58807_ok : checkTreeNode 11 72 9 [2,1,0,0,6,5,8,7,0,4] [] [] t58807 = true := by
  dsimp only [t58807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96254_ok,t96255_ok,t96256_ok,t96257_ok]
  decide +kernel
def t58806 : CertTree := (.branch false t96250 [(2,t96251),(6,t96252),(8,t96253)])
theorem t58806_ok : checkTreeNode 11 72 9 [2,1,0,8,6,5,0,7,0,4] [] [] t58806 = true := by
  dsimp only [t58806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96250_ok,t96251_ok,t96252_ok,t96253_ok]
  decide +kernel
def t58805 : CertTree := (.conflictDup 0 3 4 6)
theorem t58805_ok : checkTreeNode 11 72 9 [2,1,8,0,6,5,0,7,0,4] [] [] t58805 = true := by
  decide +kernel
def t58804 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t58804_ok : checkTreeNode 11 72 9 [2,1,0,0,6,5,0,7,0,4] [8] [] t58804 = true := by
  decide +kernel
def t58803 : CertTree := (.conflictDup 5 7 8 10)
theorem t58803_ok : checkTreeNode 11 72 9 [2,1,0,0,6,5,7,0,8,4] [] [] t58803 = true := by
  decide +kernel
def t58802 : CertTree := (.branch false t96246 [(2,t96247),(3,t96248),(8,t96249)])
theorem t58802_ok : checkTreeNode 11 72 9 [2,1,0,0,6,5,7,8,0,4] [] [] t58802 = true := by
  dsimp only [t58802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96246_ok,t96247_ok,t96248_ok,t96249_ok]
  decide +kernel
def t58801 : CertTree := (.branch false t96242 [(2,t96243),(7,t96244),(8,t96245)])
theorem t58801_ok : checkTreeNode 11 72 9 [2,1,0,8,6,5,7,0,0,4] [] [] t58801 = true := by
  dsimp only [t58801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96242_ok,t96243_ok,t96244_ok,t96245_ok]
  decide +kernel
def t58800 : CertTree := (.conflictDup 0 3 4 6)
theorem t58800_ok : checkTreeNode 11 72 9 [2,1,8,0,6,5,7,0,0,4] [] [] t58800 = true := by
  decide +kernel
def t58799 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t58799_ok : checkTreeNode 11 72 9 [2,1,0,0,6,5,7,0,0,4] [8] [] t58799 = true := by
  decide +kernel
def t58798 : CertTree := (.branch false t96238 [(2,t96239),(6,t96240),(7,t96241)])
theorem t58798_ok : checkTreeNode 11 72 9 [2,1,0,7,6,5,0,0,8,4] [] [] t58798 = true := by
  dsimp only [t58798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96238_ok,t96239_ok,t96240_ok,t96241_ok]
  decide +kernel
def t58797 : CertTree := (.branch false t96234 [(2,t96235),(6,t96236),(8,t96237)])
theorem t58797_ok : checkTreeNode 11 72 9 [2,1,0,7,6,5,0,8,0,4] [] [] t58797 = true := by
  dsimp only [t58797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96234_ok,t96235_ok,t96236_ok,t96237_ok]
  decide +kernel
def t58796 : CertTree := (.conflictDup 3 5 5 7)
theorem t58796_ok : checkTreeNode 11 72 9 [2,1,0,7,6,5,8,0,0,4] [] [] t58796 = true := by
  decide +kernel
def t58795 : CertTree := (.conflictDup 0 3 4 6)
theorem t58795_ok : checkTreeNode 11 72 9 [2,1,8,7,6,5,0,0,0,4] [] [] t58795 = true := by
  decide +kernel
def t58794 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t58794_ok : checkTreeNode 11 72 9 [2,1,0,7,6,5,0,0,0,4] [8] [] t58794 = true := by
  decide +kernel
def t58793 : CertTree := (.branch false t96230 [(2,t96231),(4,t96232),(6,t96233)])
theorem t58793_ok : checkTreeNode 11 72 9 [2,1,0,6,0,5,0,8,7,4] [] [] t58793 = true := by
  dsimp only [t58793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96230_ok,t96231_ok,t96232_ok,t96233_ok]
  decide +kernel
def t58792 : CertTree := (.branch false t96226 [(2,t96227),(4,t96228),(7,t96229)])
theorem t58792_ok : checkTreeNode 11 72 9 [2,1,0,6,0,5,8,0,7,4] [] [] t58792 = true := by
  dsimp only [t58792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96226_ok,t96227_ok,t96228_ok,t96229_ok]
  decide +kernel
def t58791 : CertTree := (.branch false t96222 [(2,t96223),(6,t96224),(7,t96225)])
theorem t58791_ok : checkTreeNode 11 72 9 [2,1,0,6,8,5,0,0,7,4] [] [] t58791 = true := by
  dsimp only [t58791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96222_ok,t96223_ok,t96224_ok,t96225_ok]
  decide +kernel
def t58790 : CertTree := (.conflictDup 0 3 8 10)
theorem t58790_ok : checkTreeNode 11 72 9 [2,1,8,6,0,5,0,0,7,4] [] [] t58790 = true := by
  decide +kernel
def t58789 : CertTree := (.dual 6 [(1,p 0x55320e61e314824418820c2)] [])
theorem t58789_ok : checkTreeNode 11 72 9 [2,1,0,6,0,5,0,0,7,4] [8] [] t58789 = true := by
  decide +kernel
def t58788 : CertTree := (.branch false t96218 [(2,t96219),(4,t96220),(6,t96221)])
theorem t58788_ok : checkTreeNode 11 72 9 [2,1,0,6,0,5,0,7,8,4] [] [] t58788 = true := by
  dsimp only [t58788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96218_ok,t96219_ok,t96220_ok,t96221_ok]
  decide +kernel
def t58787 : CertTree := (.branch false t96214 [(2,t96215),(4,t96216),(8,t96217)])
theorem t58787_ok : checkTreeNode 11 72 9 [2,1,0,6,0,5,8,7,0,4] [] [] t58787 = true := by
  dsimp only [t58787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96214_ok,t96215_ok,t96216_ok,t96217_ok]
  decide +kernel
def t58786 : CertTree := (.branch false t96210 [(2,t96211),(6,t96212),(8,t96213)])
theorem t58786_ok : checkTreeNode 11 72 9 [2,1,0,6,8,5,0,7,0,4] [] [] t58786 = true := by
  dsimp only [t58786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96210_ok,t96211_ok,t96212_ok,t96213_ok]
  decide +kernel
def t58785 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t58785_ok : checkTreeNode 11 72 9 [2,1,8,6,0,5,0,7,0,4] [] [] t58785 = true := by
  decide +kernel
def t58784 : CertTree := (.dual 4 [(1,p 0xa94941120e61a314824318818c2)] [])
theorem t58784_ok : checkTreeNode 11 72 9 [2,1,0,6,0,5,0,7,0,4] [8] [] t58784 = true := by
  decide +kernel
def t58783 : CertTree := (.conflictDup 5 7 8 10)
theorem t58783_ok : checkTreeNode 11 72 9 [2,1,0,6,0,5,7,0,8,4] [] [] t58783 = true := by
  decide +kernel
def t58782 : CertTree := (.branch false t96206 [(2,t96207),(4,t96208),(8,t96209)])
theorem t58782_ok : checkTreeNode 11 72 9 [2,1,0,6,0,5,7,8,0,4] [] [] t58782 = true := by
  dsimp only [t58782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96206_ok,t96207_ok,t96208_ok,t96209_ok]
  decide +kernel
def t58781 : CertTree := (.branch false t96202 [(2,t96203),(7,t96204),(8,t96205)])
theorem t58781_ok : checkTreeNode 11 72 9 [2,1,0,6,8,5,7,0,0,4] [] [] t58781 = true := by
  dsimp only [t58781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96202_ok,t96203_ok,t96204_ok,t96205_ok]
  decide +kernel
def t58780 : CertTree := (.dual 4 [(1,p 0x55121071a2948),(1,p 0x1544841c294a)] [])
theorem t58780_ok : checkTreeNode 11 72 9 [2,1,8,6,0,5,7,0,0,4] [] [] t58780 = true := by
  decide +kernel
def t58779 : CertTree := (.dual 6 [(1,p 0xaaa4a0e21061e394824418820c2)] [])
theorem t58779_ok : checkTreeNode 11 72 9 [2,1,0,6,0,5,7,0,0,4] [8] [] t58779 = true := by
  decide +kernel
def t58778 : CertTree := (.conflictDup 4 6 8 10)
theorem t58778_ok : checkTreeNode 11 72 9 [2,1,0,6,7,5,0,0,8,4] [] [] t58778 = true := by
  decide +kernel
def t58777 : CertTree := (.branch false t96198 [(2,t96199),(6,t96200),(8,t96201)])
theorem t58777_ok : checkTreeNode 11 72 9 [2,1,0,6,7,5,0,8,0,4] [] [] t58777 = true := by
  dsimp only [t58777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96198_ok,t96199_ok,t96200_ok,t96201_ok]
  decide +kernel
def t58776 : CertTree := (.conflictDup 3 5 5 7)
theorem t58776_ok : checkTreeNode 11 72 9 [2,1,0,6,7,5,8,0,0,4] [] [] t58776 = true := by
  decide +kernel
def t58775 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c8),(2,p 0x55554839839ca),(2,p 0x2aa9e39cc),(1,p 0xa4a439ce)] [])
theorem t58775_ok : checkTreeNode 11 72 9 [2,1,8,6,7,5,0,0,0,4] [] [] t58775 = true := by
  decide +kernel
def t58774 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t58774_ok : checkTreeNode 11 72 9 [2,1,0,6,7,5,0,0,0,4] [8] [] t58774 = true := by
  decide +kernel
def t58773 : CertTree := (.branch false t96194 [(2,t96195),(3,t96196),(5,t96197)])
theorem t58773_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,8,7,6,4] [] [] t58773 = true := by
  dsimp only [t58773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96194_ok,t96195_ok,t96196_ok,t96197_ok]
  decide +kernel
def t58772 : CertTree := (.conflictDup 4 6 7 9)
theorem t58772_ok : checkTreeNode 11 72 9 [2,1,0,0,5,8,0,7,6,4] [] [] t58772 = true := by
  decide +kernel
def t58771 : CertTree := (.conflictDup 3 5 7 9)
theorem t58771_ok : checkTreeNode 11 72 9 [2,1,0,8,5,0,0,7,6,4] [] [] t58771 = true := by
  decide +kernel
def t58770 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t58770_ok : checkTreeNode 11 72 9 [2,1,8,0,5,0,0,7,6,4] [] [] t58770 = true := by
  decide +kernel
def t58769 : CertTree := (.dual 10000 [(455,p 0x2a98c628d24418820c2),(227,p 0x2688c628d24418820c2),(454,p 0x2688c628d24418818c2),(1591,p 0x1134631458e18c4),(228,p 0xf34631448e18c4),(227,p 0x63182108)] [])
theorem t58769_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,0,7,6,4] [8] [] t58769 = true := by
  decide +kernel
def t58768 : CertTree := (.branch false t96190 [(2,t96191),(3,t96192),(5,t96193)])
theorem t58768_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,7,8,6,4] [] [] t58768 = true := by
  dsimp only [t58768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96190_ok,t96191_ok,t96192_ok,t96193_ok]
  decide +kernel
def t58767 : CertTree := (.branch false t96186 [(2,t96187),(3,t96188),(7,t96189)])
theorem t58767_ok : checkTreeNode 11 72 9 [2,1,0,0,5,8,7,0,6,4] [] [] t58767 = true := by
  dsimp only [t58767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96186_ok,t96187_ok,t96188_ok,t96189_ok]
  decide +kernel
def t58766 : CertTree := (.branch false t96182 [(2,t96183),(5,t96184),(7,t96185)])
theorem t58766_ok : checkTreeNode 11 72 9 [2,1,0,8,5,0,7,0,6,4] [] [] t58766 = true := by
  dsimp only [t58766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96182_ok,t96183_ok,t96184_ok,t96185_ok]
  decide +kernel
def t58765 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t58765_ok : checkTreeNode 11 72 9 [2,1,8,0,5,0,7,0,6,4] [] [] t58765 = true := by
  decide +kernel
def t58764 : CertTree := (.dual 50 [(3,p 0x54a41c990628f2c518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0x54841c78e628b1c318818c2),(1,p 0x842078c628b1c318818c2)] [])
theorem t58764_ok : checkTreeNode 11 72 9 [2,1,0,0,5,0,7,0,6,4] [8] [] t58764 = true := by
  decide +kernel
def t58763 : CertTree := (.branch false t96178 [(2,t96179),(3,t96180),(6,t96181)])
theorem t58763_ok : checkTreeNode 11 72 9 [2,1,0,0,5,7,0,8,6,4] [] [] t58763 = true := by
  dsimp only [t58763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96178_ok,t96179_ok,t96180_ok,t96181_ok]
  decide +kernel
def t58762 : CertTree := (.branch false t96174 [(2,t96175),(3,t96176),(7,t96177)])
theorem t58762_ok : checkTreeNode 11 72 9 [2,1,0,0,5,7,8,0,6,4] [] [] t58762 = true := by
  dsimp only [t58762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96174_ok,t96175_ok,t96176_ok,t96177_ok]
  decide +kernel
def t58761 : CertTree := (.branch false t96170 [(2,t96171),(6,t96172),(7,t96173)])
theorem t58761_ok : checkTreeNode 11 72 9 [2,1,0,8,5,7,0,0,6,4] [] [] t58761 = true := by
  dsimp only [t58761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96170_ok,t96171_ok,t96172_ok,t96173_ok]
  decide +kernel
def t58760 : CertTree := (.dual 2 [(1,p 0x4c739c2108),(1,p 0x739c2108)] [])
theorem t58760_ok : checkTreeNode 11 72 9 [2,1,8,0,5,7,0,0,6,4] [] [] t58760 = true := by
  decide +kernel
def t58759 : CertTree := (.dual 10000 [(3333,p 0x2a78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t58759_ok : checkTreeNode 11 72 9 [2,1,0,0,5,7,0,0,6,4] [8] [] t58759 = true := by
  decide +kernel
def t58758 : CertTree := (.branch false t96166 [(2,t96167),(5,t96168),(6,t96169)])
theorem t58758_ok : checkTreeNode 11 72 9 [2,1,0,7,5,0,0,8,6,4] [] [] t58758 = true := by
  dsimp only [t58758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96166_ok,t96167_ok,t96168_ok,t96169_ok]
  decide +kernel
def t58757 : CertTree := (.branch false t96162 [(2,t96163),(5,t96164),(7,t96165)])
theorem t58757_ok : checkTreeNode 11 72 9 [2,1,0,7,5,0,8,0,6,4] [] [] t58757 = true := by
  dsimp only [t58757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96162_ok,t96163_ok,t96164_ok,t96165_ok]
  decide +kernel
def t58756 : CertTree := (.branch false t96158 [(2,t96159),(6,t96160),(7,t96161)])
theorem t58756_ok : checkTreeNode 11 72 9 [2,1,0,7,5,8,0,0,6,4] [] [] t58756 = true := by
  dsimp only [t58756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t96158_ok,t96159_ok,t96160_ok,t96161_ok]
  decide +kernel
def t58755 : CertTree := (.dual 1 [(1,p 0x89e318c)] [])
theorem t58755_ok : checkTreeNode 11 72 9 [2,1,8,7,5,0,0,0,6,4] [] [] t58755 = true := by
  decide +kernel
def t58754 : CertTree := (.dual 10002 [(1667,p 0x5533c6314318824418820c2),(1666,p 0x89e318c),(1667,p 0x1e318c)] [])
theorem t58754_ok : checkTreeNode 11 72 9 [2,1,0,7,5,0,0,0,6,4] [8] [] t58754 = true := by
  decide +kernel
def t29987 : CertTree := (.conflictDup 4 6 8 10)
theorem t29987_ok : checkTreeNode 11 72 8 [2,1,0,0,6,5,0,0,7,4] [] [] t29987 = true := by
  decide +kernel
def t29986 : CertTree := (.branch false t58804 [(2,t58805),(3,t58806),(6,t58807),(8,t58808)])
theorem t29986_ok : checkTreeNode 11 72 8 [2,1,0,0,6,5,0,7,0,4] [] [] t29986 = true := by
  dsimp only [t29986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58804_ok,t58805_ok,t58806_ok,t58807_ok,t58808_ok]
  decide +kernel
def t29985 : CertTree := (.branch false t58799 [(2,t58800),(3,t58801),(7,t58802),(8,t58803)])
theorem t29985_ok : checkTreeNode 11 72 8 [2,1,0,0,6,5,7,0,0,4] [] [] t29985 = true := by
  dsimp only [t29985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58799_ok,t58800_ok,t58801_ok,t58802_ok,t58803_ok]
  decide +kernel
def t29984 : CertTree := (.branch false t58794 [(2,t58795),(6,t58796),(7,t58797),(8,t58798)])
theorem t29984_ok : checkTreeNode 11 72 8 [2,1,0,7,6,5,0,0,0,4] [] [] t29984 = true := by
  dsimp only [t29984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58794_ok,t58795_ok,t58796_ok,t58797_ok,t58798_ok]
  decide +kernel
def t29983 : CertTree := (.dual 1 [(1,p 0x1344739c2108)] [])
theorem t29983_ok : checkTreeNode 11 72 8 [2,1,7,0,6,5,0,0,0,4] [] [] t29983 = true := by
  decide +kernel
def t29982 : CertTree := (.dual 30 [(1,p 0x1555528e610728f34518828c2),(2,p 0x1555520e60e728d2c418820c2),(2,p 0xaaa78e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t29982_ok : checkTreeNode 11 72 8 [2,1,0,0,6,5,0,0,0,4] [7] [] t29982 = true := by
  decide +kernel
def t29981 : CertTree := (.branch false t58789 [(2,t58790),(4,t58791),(6,t58792),(7,t58793)])
theorem t29981_ok : checkTreeNode 11 72 8 [2,1,0,6,0,5,0,0,7,4] [] [] t29981 = true := by
  dsimp only [t29981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58789_ok,t58790_ok,t58791_ok,t58792_ok,t58793_ok]
  decide +kernel
def t29980 : CertTree := (.branch false t58784 [(2,t58785),(4,t58786),(6,t58787),(8,t58788)])
theorem t29980_ok : checkTreeNode 11 72 8 [2,1,0,6,0,5,0,7,0,4] [] [] t29980 = true := by
  dsimp only [t29980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58784_ok,t58785_ok,t58786_ok,t58787_ok,t58788_ok]
  decide +kernel
def t29979 : CertTree := (.branch false t58779 [(2,t58780),(4,t58781),(7,t58782),(8,t58783)])
theorem t29979_ok : checkTreeNode 11 72 8 [2,1,0,6,0,5,7,0,0,4] [] [] t29979 = true := by
  dsimp only [t29979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58779_ok,t58780_ok,t58781_ok,t58782_ok,t58783_ok]
  decide +kernel
def t29978 : CertTree := (.branch false t58774 [(2,t58775),(6,t58776),(7,t58777),(8,t58778)])
theorem t29978_ok : checkTreeNode 11 72 8 [2,1,0,6,7,5,0,0,0,4] [] [] t29978 = true := by
  dsimp only [t29978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58774_ok,t58775_ok,t58776_ok,t58777_ok,t58778_ok]
  decide +kernel
def t29977 : CertTree := (.dual 2 [(1,p 0x5513c7398314a)] [])
theorem t29977_ok : checkTreeNode 11 72 8 [2,1,7,6,0,5,0,0,0,4] [] [] t29977 = true := by
  decide +kernel
def t29976 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t29976_ok : checkTreeNode 11 72 8 [2,1,0,6,0,5,0,0,0,4] [7] [] t29976 = true := by
  decide +kernel
def t29975 : CertTree := (.branch false t58769 [(2,t58770),(3,t58771),(5,t58772),(6,t58773)])
theorem t29975_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,0,7,6,4] [] [] t29975 = true := by
  dsimp only [t29975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58769_ok,t58770_ok,t58771_ok,t58772_ok,t58773_ok]
  decide +kernel
def t29974 : CertTree := (.branch false t58764 [(2,t58765),(3,t58766),(5,t58767),(7,t58768)])
theorem t29974_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,7,0,6,4] [] [] t29974 = true := by
  dsimp only [t29974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58764_ok,t58765_ok,t58766_ok,t58767_ok,t58768_ok]
  decide +kernel
def t29973 : CertTree := (.branch false t58759 [(2,t58760),(3,t58761),(6,t58762),(7,t58763)])
theorem t29973_ok : checkTreeNode 11 72 8 [2,1,0,0,5,7,0,0,6,4] [] [] t29973 = true := by
  dsimp only [t29973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58759_ok,t58760_ok,t58761_ok,t58762_ok,t58763_ok]
  decide +kernel
def t29972 : CertTree := (.branch false t58754 [(2,t58755),(5,t58756),(6,t58757),(7,t58758)])
theorem t29972_ok : checkTreeNode 11 72 8 [2,1,0,7,5,0,0,0,6,4] [] [] t29972 = true := by
  dsimp only [t29972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58754_ok,t58755_ok,t58756_ok,t58757_ok,t58758_ok]
  decide +kernel
def t29971 : CertTree := (.conflictDup 0 3 8 10)
theorem t29971_ok : checkTreeNode 11 72 8 [2,1,7,0,5,0,0,0,6,4] [] [] t29971 = true := by
  decide +kernel
def t29970 : CertTree := (.dual 30 [(1,p 0xaaaa90628f34518828c2),(2,p 0xaaa88e628d2c418820c2),(2,p 0xa9e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t29970_ok : checkTreeNode 11 72 8 [2,1,0,0,5,0,0,0,6,4] [7] [] t29970 = true := by
  decide +kernel
def t12357 : CertTree := (.branch false t29982 [(2,t29983),(3,t29984),(6,t29985),(7,t29986),(8,t29987)])
theorem t12357_ok : checkTreeNode 11 72 7 [2,1,0,0,6,5,0,0,0,4] [] [] t12357 = true := by
  dsimp only [t12357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29982_ok,t29983_ok,t29984_ok,t29985_ok,t29986_ok,t29987_ok]
  decide +kernel
def t12356 : CertTree := (.branch false t29976 [(2,t29977),(4,t29978),(6,t29979),(7,t29980),(8,t29981)])
theorem t12356_ok : checkTreeNode 11 72 7 [2,1,0,6,0,5,0,0,0,4] [] [] t12356 = true := by
  dsimp only [t12356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29976_ok,t29977_ok,t29978_ok,t29979_ok,t29980_ok,t29981_ok]
  decide +kernel
def t12355 : CertTree := (.dual 1 [(1,p 0x4d11ce7162108)] [])
theorem t12355_ok : checkTreeNode 11 72 7 [2,1,6,0,0,5,0,0,0,4] [] [] t12355 = true := by
  decide +kernel
def t12354 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44f34518828c2),(2,p 0x2aaaa41cc3cd2c418820c2),(2,p 0x2aa9e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t12354_ok : checkTreeNode 11 72 7 [2,1,0,0,0,5,0,0,0,4] [6] [] t12354 = true := by
  decide +kernel
def t12353 : CertTree := (.branch false t29970 [(2,t29971),(3,t29972),(5,t29973),(6,t29974),(7,t29975)])
theorem t12353_ok : checkTreeNode 11 72 7 [2,1,0,0,5,0,0,0,6,4] [] [] t12353 = true := by
  dsimp only [t12353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29970_ok,t29971_ok,t29972_ok,t29973_ok,t29974_ok,t29975_ok]
  decide +kernel
end Pure11L72
