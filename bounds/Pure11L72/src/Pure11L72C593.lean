import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229684 : CertTree := (.conflictDup 2 4 6 9)
theorem t229684_ok : checkTreeNode 11 72 17 [3,6,16,1,10,14,4,8,5,2] [] [] t229684 = true := by
  decide +kernel
def t229683 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t229683_ok : checkTreeNode 11 72 17 [3,6,0,1,10,14,4,8,5,2] [16] [] t229683 = true := by
  decide +kernel
def t228203 : CertTree := (.branch false t229683 [(2,t229684)])
theorem t228203_ok : checkTreeNode 11 72 16 [3,6,0,1,10,14,4,8,5,2] [] [] t228203 = true := by
  dsimp only [t228203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229683_ok,t229684_ok]
  decide +kernel
def t228202 : CertTree := (.conflictDup 3 6 7 10)
theorem t228202_ok : checkTreeNode 11 72 16 [3,6,10,1,13,8,4,15,5,2] [] [] t228202 = true := by
  decide +kernel
def t228201 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228201_ok : checkTreeNode 11 72 16 [3,6,10,1,13,8,4,0,5,2] [15] [] t228201 = true := by
  decide +kernel
def t225220 : CertTree := (.advance 7 10 t228203)
theorem t225220_ok : checkTreeNode 11 72 15 [3,6,0,1,10,14,4,8,5,2] [] [] t225220 = true := by
  dsimp only [t225220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228203_ok]
  decide +kernel
def t225219 : CertTree := (.conflictDup 2 4 7 10)
theorem t225219_ok : checkTreeNode 11 72 15 [3,6,14,1,10,0,4,8,5,2] [] [] t225219 = true := by
  decide +kernel
def t225218 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t225218_ok : checkTreeNode 11 72 15 [3,6,0,1,10,0,4,8,5,2] [14] [] t225218 = true := by
  decide +kernel
def t225217 : CertTree := (.branch false t228201 [(7,t228202)])
theorem t225217_ok : checkTreeNode 11 72 15 [3,6,10,1,13,8,4,0,5,2] [] [] t225217 = true := by
  dsimp only [t225217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228201_ok,t228202_ok]
  decide +kernel
def t218952 : CertTree := (.branch false t225218 [(2,t225219),(5,t225220)])
theorem t218952_ok : checkTreeNode 11 72 14 [3,6,0,1,10,0,4,8,5,2] [] [] t218952 = true := by
  dsimp only [t218952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225218_ok,t225219_ok,t225220_ok]
  decide +kernel
def t218951 : CertTree := (.conflictDup 4 6 7 9)
theorem t218951_ok : checkTreeNode 11 72 14 [3,6,0,1,10,8,4,13,5,2] [] [] t218951 = true := by
  decide +kernel
def t218950 : CertTree := (.conflictDup 0 3 4 7)
theorem t218950_ok : checkTreeNode 11 72 14 [3,6,13,1,10,8,4,0,5,2] [] [] t218950 = true := by
  decide +kernel
def t218949 : CertTree := (.dual 9 [(1,p 0x54a41c520c34418820c2),(1,p 0x18c6)] [])
theorem t218949_ok : checkTreeNode 11 72 14 [3,6,0,1,10,8,4,0,5,2] [13] [] t218949 = true := by
  decide +kernel
def t218948 : CertTree := (.conflictDup 0 4 7 10)
theorem t218948_ok : checkTreeNode 11 72 14 [3,6,10,1,0,8,4,13,5,2] [] [] t218948 = true := by
  decide +kernel
def t218947 : CertTree := (.advance 3 5 t225217)
theorem t218947_ok : checkTreeNode 11 72 14 [3,6,10,1,13,8,4,0,5,2] [] [] t218947 = true := by
  dsimp only [t218947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225217_ok]
  decide +kernel
def t218946 : CertTree := (.dual 8 [(1,p 0x54a41c4a0c3c72902946)] [])
theorem t218946_ok : checkTreeNode 11 72 14 [3,6,10,1,0,8,4,0,5,2] [13] [] t218946 = true := by
  decide +kernel
def t218945 : CertTree := (.conflictDup 5 7 7 10)
theorem t218945_ok : checkTreeNode 11 72 14 [3,8,0,1,6,13,4,5,10,2] [] [] t218945 = true := by
  decide +kernel
def t218944 : CertTree := (.conflictDup 1 3 6 10)
theorem t218944_ok : checkTreeNode 11 72 14 [3,8,13,1,6,0,4,5,10,2] [] [] t218944 = true := by
  decide +kernel
def t218943 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t218943_ok : checkTreeNode 11 72 14 [3,8,0,1,6,0,4,5,10,2] [13] [] t218943 = true := by
  decide +kernel
def t218942 : CertTree := (.conflictDup 3 7 7 10)
theorem t218942_ok : checkTreeNode 11 72 14 [3,7,0,1,11,5,4,13,6,2] [] [] t218942 = true := by
  decide +kernel
def t218941 : CertTree := (.conflictDup 1 3 4 7)
theorem t218941_ok : checkTreeNode 11 72 14 [3,7,13,1,11,5,4,0,6,2] [] [] t218941 = true := by
  decide +kernel
def t218940 : CertTree := (.dual 9 [(1,p 0x54a41c520c34418820c2),(1,p 0x18c6)] [])
theorem t218940_ok : checkTreeNode 11 72 14 [3,7,0,1,11,5,4,0,6,2] [13] [] t218940 = true := by
  decide +kernel
def t218939 : CertTree := (.conflictDup 0 3 7 10)
theorem t218939_ok : checkTreeNode 11 72 14 [3,7,11,1,0,5,4,13,6,2] [] [] t218939 = true := by
  decide +kernel
def t218938 : CertTree := (.conflictDup 0 4 4 7)
theorem t218938_ok : checkTreeNode 11 72 14 [3,7,11,1,13,5,4,0,6,2] [] [] t218938 = true := by
  decide +kernel
def t218937 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t218937_ok : checkTreeNode 11 72 14 [3,7,11,1,0,5,4,0,6,2] [13] [] t218937 = true := by
  decide +kernel
def t218936 : CertTree := (.conflictDup 0 3 6 8)
theorem t218936_ok : checkTreeNode 11 72 14 [3,8,6,1,0,5,4,13,10,2] [] [] t218936 = true := by
  decide +kernel
def t218935 : CertTree := (.conflictDup 0 4 4 6)
theorem t218935_ok : checkTreeNode 11 72 14 [3,8,6,1,13,5,4,0,10,2] [] [] t218935 = true := by
  decide +kernel
def t218934 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t218934_ok : checkTreeNode 11 72 14 [3,8,6,1,0,5,4,0,10,2] [13] [] t218934 = true := by
  decide +kernel
def t218933 : CertTree := (.conflictDup 5 7 7 10)
theorem t218933_ok : checkTreeNode 11 72 14 [3,0,10,1,5,13,4,8,7,2] [] [] t218933 = true := by
  decide +kernel
def t218932 : CertTree := (.conflictDup 0 2 2 5)
theorem t218932_ok : checkTreeNode 11 72 14 [3,13,10,1,5,0,4,8,7,2] [] [] t218932 = true := by
  decide +kernel
def t218931 : CertTree := (.dual 30 [(1,p 0x548314398818c3162882),(2,p 0x22398a18c4122082),(2,p 0xf18c50e1882),(1,p 0x18c60a1082)] [])
theorem t218931_ok : checkTreeNode 11 72 14 [3,0,10,1,5,0,4,8,7,2] [13] [] t218931 = true := by
  decide +kernel
def t218930 : CertTree := (.conflictDup 5 7 7 10)
theorem t218930_ok : checkTreeNode 11 72 14 [3,9,0,1,5,13,4,7,8,2] [] [] t218930 = true := by
  decide +kernel
def t218929 : CertTree := (.conflictDup 2 5 6 9)
theorem t218929_ok : checkTreeNode 11 72 14 [3,9,13,1,5,0,4,7,8,2] [] [] t218929 = true := by
  decide +kernel
def t218928 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t218928_ok : checkTreeNode 11 72 14 [3,9,0,1,5,0,4,7,8,2] [13] [] t218928 = true := by
  decide +kernel
def t218927 : CertTree := (.conflictDup 3 6 7 10)
theorem t218927_ok : checkTreeNode 11 72 14 [3,7,0,1,5,13,4,8,9,2] [] [] t218927 = true := by
  decide +kernel
def t218926 : CertTree := (.conflictDup 2 5 7 10)
theorem t218926_ok : checkTreeNode 11 72 14 [3,7,13,1,5,0,4,8,9,2] [] [] t218926 = true := by
  decide +kernel
def t218925 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t218925_ok : checkTreeNode 11 72 14 [3,7,0,1,5,0,4,8,9,2] [13] [] t218925 = true := by
  decide +kernel
def t205200 : CertTree := (.conflictDup 1 3 7 10)
theorem t205200_ok : checkTreeNode 11 72 13 [3,11,8,1,0,6,4,12,5,2] [] [] t205200 = true := by
  decide +kernel
def t205199 : CertTree := (.conflictDup 0 3 4 7)
theorem t205199_ok : checkTreeNode 11 72 13 [3,11,8,1,12,6,4,0,5,2] [] [] t205199 = true := by
  decide +kernel
def t205198 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t205198_ok : checkTreeNode 11 72 13 [3,11,8,1,0,6,4,0,5,2] [12] [] t205198 = true := by
  decide +kernel
def t205197 : CertTree := (.advance 7 9 t218952)
theorem t205197_ok : checkTreeNode 11 72 13 [3,6,0,1,10,0,4,8,5,2] [] [] t205197 = true := by
  dsimp only [t205197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218952_ok]
  decide +kernel
def t205196 : CertTree := (.branch false t218949 [(2,t218950),(7,t218951)])
theorem t205196_ok : checkTreeNode 11 72 13 [3,6,0,1,10,8,4,0,5,2] [] [] t205196 = true := by
  dsimp only [t205196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218949_ok,t218950_ok,t218951_ok]
  decide +kernel
def t205195 : CertTree := (.branch false t218946 [(4,t218947),(7,t218948)])
theorem t205195_ok : checkTreeNode 11 72 13 [3,6,10,1,0,8,4,0,5,2] [] [] t205195 = true := by
  dsimp only [t205195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218946_ok,t218947_ok,t218948_ok]
  decide +kernel
def t205194 : CertTree := (.conflictDup 3 6 6 10)
theorem t205194_ok : checkTreeNode 11 72 13 [3,11,0,1,6,12,4,5,8,2] [] [] t205194 = true := by
  decide +kernel
def t205193 : CertTree := (.conflictDup 2 4 7 9)
theorem t205193_ok : checkTreeNode 11 72 13 [3,11,12,1,6,0,4,5,8,2] [] [] t205193 = true := by
  decide +kernel
def t205192 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205192_ok : checkTreeNode 11 72 13 [3,11,0,1,6,0,4,5,8,2] [12] [] t205192 = true := by
  decide +kernel
def t205191 : CertTree := (.branch false t218943 [(2,t218944),(5,t218945)])
theorem t205191_ok : checkTreeNode 11 72 13 [3,8,0,1,6,0,4,5,10,2] [] [] t205191 = true := by
  dsimp only [t205191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218943_ok,t218944_ok,t218945_ok]
  decide +kernel
def t205190 : CertTree := (.branch false t218940 [(2,t218941),(7,t218942)])
theorem t205190_ok : checkTreeNode 11 72 13 [3,7,0,1,11,5,4,0,6,2] [] [] t205190 = true := by
  dsimp only [t205190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218940_ok,t218941_ok,t218942_ok]
  decide +kernel
def t205189 : CertTree := (.branch false t218937 [(4,t218938),(7,t218939)])
theorem t205189_ok : checkTreeNode 11 72 13 [3,7,11,1,0,5,4,0,6,2] [] [] t205189 = true := by
  dsimp only [t205189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218937_ok,t218938_ok,t218939_ok]
  decide +kernel
def t205188 : CertTree := (.branch false t218934 [(4,t218935),(7,t218936)])
theorem t205188_ok : checkTreeNode 11 72 13 [3,8,6,1,0,5,4,0,10,2] [] [] t205188 = true := by
  dsimp only [t205188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218934_ok,t218935_ok,t218936_ok]
  decide +kernel
def t205187 : CertTree := (.branch false t218931 [(1,t218932),(5,t218933)])
theorem t205187_ok : checkTreeNode 11 72 13 [3,0,10,1,5,0,4,8,7,2] [] [] t205187 = true := by
  dsimp only [t205187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218931_ok,t218932_ok,t218933_ok]
  decide +kernel
def t205186 : CertTree := (.conflictDup 4 6 7 9)
theorem t205186_ok : checkTreeNode 11 72 13 [3,8,0,1,5,12,4,10,7,2] [] [] t205186 = true := by
  decide +kernel
def t205185 : CertTree := (.conflictDup 0 3 6 10)
theorem t205185_ok : checkTreeNode 11 72 13 [3,8,12,1,5,0,4,10,7,2] [] [] t205185 = true := by
  decide +kernel
def t205184 : CertTree := (.dual 7 [(1,p 0x44731439882c418820c2)] [])
theorem t205184_ok : checkTreeNode 11 72 13 [3,8,0,1,5,0,4,10,7,2] [12] [] t205184 = true := by
  decide +kernel
def t205183 : CertTree := (.conflictDup 4 7 7 9)
theorem t205183_ok : checkTreeNode 11 72 13 [3,8,0,1,5,10,4,12,7,2] [] [] t205183 = true := by
  decide +kernel
def t205182 : CertTree := (.conflictDup 1 3 3 7)
theorem t205182_ok : checkTreeNode 11 72 13 [3,8,12,1,5,10,4,0,7,2] [] [] t205182 = true := by
  decide +kernel
def t205181 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t205181_ok : checkTreeNode 11 72 13 [3,8,0,1,5,10,4,0,7,2] [12] [] t205181 = true := by
  decide +kernel
def t205180 : CertTree := (.branch false t218928 [(2,t218929),(5,t218930)])
theorem t205180_ok : checkTreeNode 11 72 13 [3,9,0,1,5,0,4,7,8,2] [] [] t205180 = true := by
  dsimp only [t205180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218928_ok,t218929_ok,t218930_ok]
  decide +kernel
def t205179 : CertTree := (.branch false t218925 [(2,t218926),(5,t218927)])
theorem t205179_ok : checkTreeNode 11 72 13 [3,7,0,1,5,0,4,8,9,2] [] [] t205179 = true := by
  dsimp only [t205179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218925_ok,t218926_ok,t218927_ok]
  decide +kernel
def t180162 : CertTree := (.conflictDup 4 7 7 10)
theorem t180162_ok : checkTreeNode 11 72 12 [3,0,0,1,8,6,4,11,5,2] [] [] t180162 = true := by
  decide +kernel
def t180161 : CertTree := (.dual 13 [(1,p 0x2a520e2106162082),(1,p 0x152907122082)] [])
theorem t180161_ok : checkTreeNode 11 72 12 [3,0,11,1,8,6,4,0,5,2] [] [] t180161 = true := by
  decide +kernel
def t180160 : CertTree := (.conflictDup 0 2 4 6)
theorem t180160_ok : checkTreeNode 11 72 12 [3,11,0,1,8,6,4,0,5,2] [] [] t180160 = true := by
  decide +kernel
def t180159 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t180159_ok : checkTreeNode 11 72 12 [3,0,0,1,8,6,4,0,5,2] [11] [] t180159 = true := by
  decide +kernel
def t180158 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082)] [])
theorem t180158_ok : checkTreeNode 11 72 12 [3,0,8,1,0,6,4,11,5,2] [] [] t180158 = true := by
  decide +kernel
def t180157 : CertTree := (.dual 13 [(1,p 0x2a520e2106162082),(1,p 0x152907122082)] [])
theorem t180157_ok : checkTreeNode 11 72 12 [3,0,8,1,11,6,4,0,5,2] [] [] t180157 = true := by
  decide +kernel
def t180156 : CertTree := (.branch false t205198 [(4,t205199),(7,t205200)])
theorem t180156_ok : checkTreeNode 11 72 12 [3,11,8,1,0,6,4,0,5,2] [] [] t180156 = true := by
  dsimp only [t180156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205198_ok,t205199_ok,t205200_ok]
  decide +kernel
def t180155 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t180155_ok : checkTreeNode 11 72 12 [3,0,8,1,0,6,4,0,5,2] [11] [] t180155 = true := by
  decide +kernel
def t180154 : CertTree := (.conflictDup 3 5 6 8)
theorem t180154_ok : checkTreeNode 11 72 12 [3,6,0,1,11,10,4,8,5,2] [] [] t180154 = true := by
  decide +kernel
def t180153 : CertTree := (.conflictDup 1 3 6 9)
theorem t180153_ok : checkTreeNode 11 72 12 [3,6,11,1,0,10,4,8,5,2] [] [] t180153 = true := by
  decide +kernel
def t180152 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180152_ok : checkTreeNode 11 72 12 [3,6,0,1,0,10,4,8,5,2] [11] [] t180152 = true := by
  decide +kernel
def t180151 : CertTree := (.advance 6 8 t205197)
theorem t180151_ok : checkTreeNode 11 72 12 [3,6,0,1,10,0,4,8,5,2] [] [] t180151 = true := by
  dsimp only [t180151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205197_ok]
  decide +kernel
def t180150 : CertTree := (.conflictDup 4 6 6 9)
theorem t180150_ok : checkTreeNode 11 72 12 [3,6,0,1,11,8,4,10,5,2] [] [] t180150 = true := by
  decide +kernel
def t180149 : CertTree := (.conflictDup 1 3 7 10)
theorem t180149_ok : checkTreeNode 11 72 12 [3,6,11,1,0,8,4,10,5,2] [] [] t180149 = true := by
  decide +kernel
def t180148 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t180148_ok : checkTreeNode 11 72 12 [3,6,0,1,0,8,4,10,5,2] [11] [] t180148 = true := by
  decide +kernel
def t180147 : CertTree := (.advance 5 7 t205196)
theorem t180147_ok : checkTreeNode 11 72 12 [3,6,0,1,10,8,4,0,5,2] [] [] t180147 = true := by
  dsimp only [t180147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205196_ok]
  decide +kernel
def t180146 : CertTree := (.advance 5 7 t205195)
theorem t180146_ok : checkTreeNode 11 72 12 [3,6,10,1,0,8,4,0,5,2] [] [] t180146 = true := by
  dsimp only [t180146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205195_ok]
  decide +kernel
def t180145 : CertTree := (.conflictDup 5 7 7 10)
theorem t180145_ok : checkTreeNode 11 72 12 [3,0,0,1,6,11,4,5,8,2] [] [] t180145 = true := by
  decide +kernel
def t180144 : CertTree := (.dual 9998 [(714,p 0x548314398818c3162882),(2143,p 0x18c60a1082)] [])
theorem t180144_ok : checkTreeNode 11 72 12 [3,0,11,1,6,0,4,5,8,2] [] [] t180144 = true := by
  decide +kernel
def t180143 : CertTree := (.branch false t205192 [(2,t205193),(5,t205194)])
theorem t180143_ok : checkTreeNode 11 72 12 [3,11,0,1,6,0,4,5,8,2] [] [] t180143 = true := by
  dsimp only [t180143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205192_ok,t205193_ok,t205194_ok]
  decide +kernel
def t180142 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t180142_ok : checkTreeNode 11 72 12 [3,0,0,1,6,0,4,5,8,2] [11] [] t180142 = true := by
  decide +kernel
def t180141 : CertTree := (.advance 8 10 t205191)
theorem t180141_ok : checkTreeNode 11 72 12 [3,8,0,1,6,0,4,5,10,2] [] [] t180141 = true := by
  dsimp only [t180141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205191_ok]
  decide +kernel
def t180140 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t180140_ok : checkTreeNode 11 72 12 [3,7,0,1,0,5,4,11,6,2] [] [] t180140 = true := by
  decide +kernel
def t180139 : CertTree := (.advance 3 5 t205190)
theorem t180139_ok : checkTreeNode 11 72 12 [3,7,0,1,11,5,4,0,6,2] [] [] t180139 = true := by
  dsimp only [t180139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205190_ok]
  decide +kernel
def t180138 : CertTree := (.advance 2 4 t205189)
theorem t180138_ok : checkTreeNode 11 72 12 [3,7,11,1,0,5,4,0,6,2] [] [] t180138 = true := by
  dsimp only [t180138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205189_ok]
  decide +kernel
def t180137 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t180137_ok : checkTreeNode 11 72 12 [3,7,0,1,0,5,4,0,6,2] [11] [] t180137 = true := by
  decide +kernel
def t180136 : CertTree := (.advance 8 10 t205188)
theorem t180136_ok : checkTreeNode 11 72 12 [3,8,6,1,0,5,4,0,10,2] [] [] t180136 = true := by
  dsimp only [t180136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205188_ok]
  decide +kernel
def t180135 : CertTree := (.advance 6 8 t205187)
theorem t180135_ok : checkTreeNode 11 72 12 [3,0,10,1,5,0,4,8,7,2] [] [] t180135 = true := by
  dsimp only [t180135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205187_ok]
  decide +kernel
def t180134 : CertTree := (.conflictDup 3 6 7 10)
theorem t180134_ok : checkTreeNode 11 72 12 [3,10,0,1,5,11,4,8,7,2] [] [] t180134 = true := by
  decide +kernel
def t180133 : CertTree := (.conflictDup 2 5 7 10)
theorem t180133_ok : checkTreeNode 11 72 12 [3,10,11,1,5,0,4,8,7,2] [] [] t180133 = true := by
  decide +kernel
def t180132 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180132_ok : checkTreeNode 11 72 12 [3,10,0,1,5,0,4,8,7,2] [11] [] t180132 = true := by
  decide +kernel
def t180131 : CertTree := (.branch false t205184 [(2,t205185),(5,t205186)])
theorem t180131_ok : checkTreeNode 11 72 12 [3,8,0,1,5,0,4,10,7,2] [] [] t180131 = true := by
  dsimp only [t180131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205184_ok,t205185_ok,t205186_ok]
  decide +kernel
def t180130 : CertTree := (.branch false t205181 [(2,t205182),(7,t205183)])
theorem t180130_ok : checkTreeNode 11 72 12 [3,8,0,1,5,10,4,0,7,2] [] [] t180130 = true := by
  dsimp only [t180130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205181_ok,t205182_ok,t205183_ok]
  decide +kernel
def t180129 : CertTree := (.advance 0 2 t205180)
theorem t180129_ok : checkTreeNode 11 72 12 [3,9,0,1,5,0,4,7,8,2] [] [] t180129 = true := by
  dsimp only [t180129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205180_ok]
  decide +kernel
def t180128 : CertTree := (.advance 6 8 t205179)
theorem t180128_ok : checkTreeNode 11 72 12 [3,7,0,1,5,0,4,8,9,2] [] [] t180128 = true := by
  dsimp only [t180128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205179_ok]
  decide +kernel
def t146458 : CertTree := (.branch false t180159 [(1,t180160),(2,t180161),(7,t180162)])
theorem t146458_ok : checkTreeNode 11 72 11 [3,0,0,1,8,6,4,0,5,2] [] [] t146458 = true := by
  dsimp only [t146458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180159_ok,t180160_ok,t180161_ok,t180162_ok]
  decide +kernel
def t146457 : CertTree := (.branch false t180155 [(1,t180156),(4,t180157),(7,t180158)])
theorem t146457_ok : checkTreeNode 11 72 11 [3,0,8,1,0,6,4,0,5,2] [] [] t146457 = true := by
  dsimp only [t146457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180155_ok,t180156_ok,t180157_ok,t180158_ok]
  decide +kernel
def t146456 : CertTree := (.branch false t180152 [(2,t180153),(4,t180154)])
theorem t146456_ok : checkTreeNode 11 72 11 [3,6,0,1,0,10,4,8,5,2] [] [] t146456 = true := by
  dsimp only [t146456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180152_ok,t180153_ok,t180154_ok]
  decide +kernel
def t146455 : CertTree := (.advance 3 5 t180151)
theorem t146455_ok : checkTreeNode 11 72 11 [3,6,0,1,10,0,4,8,5,2] [] [] t146455 = true := by
  dsimp only [t146455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180151_ok]
  decide +kernel
def t146454 : CertTree := (.conflictDup 0 3 6 10)
theorem t146454_ok : checkTreeNode 11 72 11 [3,6,10,1,0,0,4,8,5,2] [] [] t146454 = true := by
  decide +kernel
def t146453 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t146453_ok : checkTreeNode 11 72 11 [3,6,0,1,0,0,4,8,5,2] [10] [] t146453 = true := by
  decide +kernel
def t146452 : CertTree := (.branch false t180148 [(2,t180149),(4,t180150)])
theorem t146452_ok : checkTreeNode 11 72 11 [3,6,0,1,0,8,4,10,5,2] [] [] t146452 = true := by
  dsimp only [t146452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180148_ok,t180149_ok,t180150_ok]
  decide +kernel
def t146451 : CertTree := (.advance 3 5 t180147)
theorem t146451_ok : checkTreeNode 11 72 11 [3,6,0,1,10,8,4,0,5,2] [] [] t146451 = true := by
  dsimp only [t146451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180147_ok]
  decide +kernel
def t146450 : CertTree := (.advance 2 4 t180146)
theorem t146450_ok : checkTreeNode 11 72 11 [3,6,10,1,0,8,4,0,5,2] [] [] t146450 = true := by
  dsimp only [t146450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180146_ok]
  decide +kernel
def t146449 : CertTree := (.dual 7 [(1,p 0x2a520e21061e31482c418820c2)] [])
theorem t146449_ok : checkTreeNode 11 72 11 [3,6,0,1,0,8,4,0,5,2] [10] [] t146449 = true := by
  decide +kernel
def t146448 : CertTree := (.branch false t180142 [(1,t180143),(2,t180144),(5,t180145)])
theorem t146448_ok : checkTreeNode 11 72 11 [3,0,0,1,6,0,4,5,8,2] [] [] t146448 = true := by
  dsimp only [t146448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180142_ok,t180143_ok,t180144_ok,t180145_ok]
  decide +kernel
def t146447 : CertTree := (.advance 0 2 t180141)
theorem t146447_ok : checkTreeNode 11 72 11 [3,8,0,1,6,0,4,5,10,2] [] [] t146447 = true := by
  dsimp only [t146447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180141_ok]
  decide +kernel
def t146446 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t146446_ok : checkTreeNode 11 72 11 [3,8,0,1,6,10,4,5,0,2] [] [] t146446 = true := by
  decide +kernel
def t146445 : CertTree := (.conflictDup 0 2 2 4)
theorem t146445_ok : checkTreeNode 11 72 11 [3,8,10,1,6,0,4,5,0,2] [] [] t146445 = true := by
  decide +kernel
def t146444 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t146444_ok : checkTreeNode 11 72 11 [3,8,0,1,6,0,4,5,0,2] [10] [] t146444 = true := by
  decide +kernel
def t146443 : CertTree := (.branch false t180137 [(2,t180138),(4,t180139),(7,t180140)])
theorem t146443_ok : checkTreeNode 11 72 11 [3,7,0,1,0,5,4,0,6,2] [] [] t146443 = true := by
  dsimp only [t146443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180137_ok,t180138_ok,t180139_ok,t180140_ok]
  decide +kernel
def t146442 : CertTree := (.advance 0 2 t180136)
theorem t146442_ok : checkTreeNode 11 72 11 [3,8,6,1,0,5,4,0,10,2] [] [] t146442 = true := by
  dsimp only [t146442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180136_ok]
  decide +kernel
def t146441 : CertTree := (.conflictDup 1 3 6 8)
theorem t146441_ok : checkTreeNode 11 72 11 [3,8,6,1,0,5,4,10,0,2] [] [] t146441 = true := by
  decide +kernel
def t146440 : CertTree := (.conflictDup 1 4 4 6)
theorem t146440_ok : checkTreeNode 11 72 11 [3,8,6,1,10,5,4,0,0,2] [] [] t146440 = true := by
  decide +kernel
def t146439 : CertTree := (.dual 30 [(1,p 0x55529071483111ca40c51852882942),(2,p 0x1554a41c420c3c62902946),(2,p 0x1529081a2948),(1,p 0xa4a4294a)] [])
theorem t146439_ok : checkTreeNode 11 72 11 [3,8,6,1,0,5,4,0,0,2] [10] [] t146439 = true := by
  decide +kernel
def t146438 : CertTree := (.conflictDup 4 6 7 9)
theorem t146438_ok : checkTreeNode 11 72 11 [3,0,0,1,5,10,4,8,7,2] [] [] t146438 = true := by
  decide +kernel
def t146437 : CertTree := (.advance 2 4 t180135)
theorem t146437_ok : checkTreeNode 11 72 11 [3,0,10,1,5,0,4,8,7,2] [] [] t146437 = true := by
  dsimp only [t146437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180135_ok]
  decide +kernel
def t146436 : CertTree := (.branch false t180132 [(2,t180133),(5,t180134)])
theorem t146436_ok : checkTreeNode 11 72 11 [3,10,0,1,5,0,4,8,7,2] [] [] t146436 = true := by
  dsimp only [t146436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180132_ok,t180133_ok,t180134_ok]
  decide +kernel
def t146435 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t146435_ok : checkTreeNode 11 72 11 [3,0,0,1,5,0,4,8,7,2] [10] [] t146435 = true := by
  decide +kernel
def t146434 : CertTree := (.advance 0 2 t180131)
theorem t146434_ok : checkTreeNode 11 72 11 [3,8,0,1,5,0,4,10,7,2] [] [] t146434 = true := by
  dsimp only [t146434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180131_ok]
  decide +kernel
def t146433 : CertTree := (.advance 0 2 t180130)
theorem t146433_ok : checkTreeNode 11 72 11 [3,8,0,1,5,10,4,0,7,2] [] [] t146433 = true := by
  dsimp only [t146433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180130_ok]
  decide +kernel
def t146432 : CertTree := (.conflictDup 0 2 2 4)
theorem t146432_ok : checkTreeNode 11 72 11 [3,8,10,1,5,0,4,0,7,2] [] [] t146432 = true := by
  decide +kernel
def t146431 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t146431_ok : checkTreeNode 11 72 11 [3,8,0,1,5,0,4,0,7,2] [10] [] t146431 = true := by
  decide +kernel
def t146430 : CertTree := (.advance 6 8 t180129)
theorem t146430_ok : checkTreeNode 11 72 11 [3,9,0,1,5,0,4,7,8,2] [] [] t146430 = true := by
  dsimp only [t146430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180129_ok]
  decide +kernel
def t146429 : CertTree := (.advance 8 10 t180128)
theorem t146429_ok : checkTreeNode 11 72 11 [3,7,0,1,5,0,4,8,9,2] [] [] t146429 = true := by
  dsimp only [t146429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180128_ok]
  decide +kernel
def t107289 : CertTree := (.advance 5 7 t146458)
theorem t107289_ok : checkTreeNode 11 72 10 [3,0,0,1,8,6,4,0,5,2] [] [] t107289 = true := by
  dsimp only [t107289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146458_ok]
  decide +kernel
def t107288 : CertTree := (.advance 5 7 t146457)
theorem t107288_ok : checkTreeNode 11 72 10 [3,0,8,1,0,6,4,0,5,2] [] [] t107288 = true := by
  dsimp only [t107288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146457_ok]
  decide +kernel
def t107287 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t107287_ok : checkTreeNode 11 72 10 [3,8,0,1,0,6,4,9,5,2] [] [] t107287 = true := by
  decide +kernel
def t107286 : CertTree := (.conflictDup 3 5 5 7)
theorem t107286_ok : checkTreeNode 11 72 10 [3,8,0,1,9,6,4,0,5,2] [] [] t107286 = true := by
  decide +kernel
def t107285 : CertTree := (.conflictDup 2 4 5 7)
theorem t107285_ok : checkTreeNode 11 72 10 [3,8,9,1,0,6,4,0,5,2] [] [] t107285 = true := by
  decide +kernel
def t107284 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t107284_ok : checkTreeNode 11 72 10 [3,8,0,1,0,6,4,0,5,2] [9] [] t107284 = true := by
  decide +kernel
def t107283 : CertTree := (.branch false t146453 [(2,t146454),(4,t146455),(5,t146456)])
theorem t107283_ok : checkTreeNode 11 72 10 [3,6,0,1,0,0,4,8,5,2] [] [] t107283 = true := by
  dsimp only [t107283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146453_ok,t146454_ok,t146455_ok,t146456_ok]
  decide +kernel
def t107282 : CertTree := (.branch false t146449 [(2,t146450),(4,t146451),(7,t146452)])
theorem t107282_ok : checkTreeNode 11 72 10 [3,6,0,1,0,8,4,0,5,2] [] [] t107282 = true := by
  dsimp only [t107282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146449_ok,t146450_ok,t146451_ok,t146452_ok]
  decide +kernel
def t107281 : CertTree := (.advance 8 10 t146448)
theorem t107281_ok : checkTreeNode 11 72 10 [3,0,0,1,6,0,4,5,8,2] [] [] t107281 = true := by
  dsimp only [t107281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146448_ok]
  decide +kernel
def t107280 : CertTree := (.branch false t146444 [(2,t146445),(5,t146446),(8,t146447)])
theorem t107280_ok : checkTreeNode 11 72 10 [3,8,0,1,6,0,4,5,0,2] [] [] t107280 = true := by
  dsimp only [t107280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146444_ok,t146445_ok,t146446_ok,t146447_ok]
  decide +kernel
def t107279 : CertTree := (.advance 0 2 t146443)
theorem t107279_ok : checkTreeNode 11 72 10 [3,7,0,1,0,5,4,0,6,2] [] [] t107279 = true := by
  dsimp only [t107279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146443_ok]
  decide +kernel
def t107278 : CertTree := (.branch false t146439 [(4,t146440),(7,t146441),(8,t146442)])
theorem t107278_ok : checkTreeNode 11 72 10 [3,8,6,1,0,5,4,0,0,2] [] [] t107278 = true := by
  dsimp only [t107278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146439_ok,t146440_ok,t146441_ok,t146442_ok]
  decide +kernel
def t107277 : CertTree := (.branch false t146435 [(1,t146436),(2,t146437),(5,t146438)])
theorem t107277_ok : checkTreeNode 11 72 10 [3,0,0,1,5,0,4,8,7,2] [] [] t107277 = true := by
  dsimp only [t107277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146435_ok,t146436_ok,t146437_ok,t146438_ok]
  decide +kernel
def t107276 : CertTree := (.branch false t146431 [(2,t146432),(5,t146433),(7,t146434)])
theorem t107276_ok : checkTreeNode 11 72 10 [3,8,0,1,5,0,4,0,7,2] [] [] t107276 = true := by
  dsimp only [t107276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146431_ok,t146432_ok,t146433_ok,t146434_ok]
  decide +kernel
def t107275 : CertTree := (.conflictDup 3 6 7 9)
theorem t107275_ok : checkTreeNode 11 72 10 [3,0,0,1,5,9,4,7,8,2] [] [] t107275 = true := by
  decide +kernel
def t107274 : CertTree := (.conflictDup 2 4 8 10)
theorem t107274_ok : checkTreeNode 11 72 10 [3,0,9,1,5,0,4,7,8,2] [] [] t107274 = true := by
  decide +kernel
def t107273 : CertTree := (.advance 8 10 t146430)
theorem t107273_ok : checkTreeNode 11 72 10 [3,9,0,1,5,0,4,7,8,2] [] [] t107273 = true := by
  dsimp only [t107273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146430_ok]
  decide +kernel
def t107272 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t107272_ok : checkTreeNode 11 72 10 [3,0,0,1,5,0,4,7,8,2] [9] [] t107272 = true := by
  decide +kernel
def t107271 : CertTree := (.advance 0 2 t146429)
theorem t107271_ok : checkTreeNode 11 72 10 [3,7,0,1,5,0,4,8,9,2] [] [] t107271 = true := by
  dsimp only [t107271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t146429_ok]
  decide +kernel
def t107270 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t107270_ok : checkTreeNode 11 72 10 [3,7,0,1,5,9,4,8,0,2] [] [] t107270 = true := by
  decide +kernel
def t107269 : CertTree := (.conflictDup 0 2 2 4)
theorem t107269_ok : checkTreeNode 11 72 10 [3,7,9,1,5,0,4,8,0,2] [] [] t107269 = true := by
  decide +kernel
def t107268 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t107268_ok : checkTreeNode 11 72 10 [3,7,0,1,5,0,4,8,0,2] [9] [] t107268 = true := by
  decide +kernel
def t67899 : CertTree := (.dual 10002 [(556,p 0x3c72905922082),(555,p 0x3c62905922082),(556,p 0x3c62904921082)] [])
theorem t67899_ok : checkTreeNode 11 72 9 [3,0,0,1,0,6,4,8,5,2] [] [] t67899 = true := by
  decide +kernel
def t67898 : CertTree := (.advance 3 5 t107289)
theorem t67898_ok : checkTreeNode 11 72 9 [3,0,0,1,8,6,4,0,5,2] [] [] t67898 = true := by
  dsimp only [t67898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107289_ok]
  decide +kernel
def t67897 : CertTree := (.advance 2 4 t107288)
theorem t67897_ok : checkTreeNode 11 72 9 [3,0,8,1,0,6,4,0,5,2] [] [] t67897 = true := by
  dsimp only [t67897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107288_ok]
  decide +kernel
def t67896 : CertTree := (.branch false t107284 [(2,t107285),(4,t107286),(7,t107287)])
theorem t67896_ok : checkTreeNode 11 72 9 [3,8,0,1,0,6,4,0,5,2] [] [] t67896 = true := by
  dsimp only [t67896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107284_ok,t107285_ok,t107286_ok,t107287_ok]
  decide +kernel
def t67895 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t67895_ok : checkTreeNode 11 72 9 [3,0,0,1,0,6,4,0,5,2] [8] [] t67895 = true := by
  decide +kernel
def t67894 : CertTree := (.advance 0 2 t107283)
theorem t67894_ok : checkTreeNode 11 72 9 [3,6,0,1,0,0,4,8,5,2] [] [] t67894 = true := by
  dsimp only [t67894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107283_ok]
  decide +kernel
def t67893 : CertTree := (.advance 0 2 t107282)
theorem t67893_ok : checkTreeNode 11 72 9 [3,6,0,1,0,8,4,0,5,2] [] [] t67893 = true := by
  dsimp only [t67893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107282_ok]
  decide +kernel
def t67892 : CertTree := (.conflictDup 0 2 3 5)
theorem t67892_ok : checkTreeNode 11 72 9 [3,6,0,1,8,0,4,0,5,2] [] [] t67892 = true := by
  decide +kernel
def t67891 : CertTree := (.conflictDup 0 2 2 4)
theorem t67891_ok : checkTreeNode 11 72 9 [3,6,8,1,0,0,4,0,5,2] [] [] t67891 = true := by
  decide +kernel
def t67890 : CertTree := (.dual 9998 [(667,p 0x54a41c99e39482c518820c2),(666,p 0x54a41c89e39482c418820c2)] [])
theorem t67890_ok : checkTreeNode 11 72 9 [3,6,0,1,0,0,4,0,5,2] [8] [] t67890 = true := by
  decide +kernel
def t67889 : CertTree := (.advance 6 8 t107281)
theorem t67889_ok : checkTreeNode 11 72 9 [3,0,0,1,6,0,4,5,8,2] [] [] t67889 = true := by
  dsimp only [t67889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107281_ok]
  decide +kernel
def t67888 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t67888_ok : checkTreeNode 11 72 9 [3,0,0,1,6,8,4,5,0,2] [] [] t67888 = true := by
  decide +kernel
def t67887 : CertTree := (.conflictDup 2 4 6 8)
theorem t67887_ok : checkTreeNode 11 72 9 [3,0,8,1,6,0,4,5,0,2] [] [] t67887 = true := by
  decide +kernel
def t67886 : CertTree := (.advance 6 8 t107280)
theorem t67886_ok : checkTreeNode 11 72 9 [3,8,0,1,6,0,4,5,0,2] [] [] t67886 = true := by
  dsimp only [t67886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107280_ok]
  decide +kernel
def t67885 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t67885_ok : checkTreeNode 11 72 9 [3,0,0,1,6,0,4,5,0,2] [8] [] t67885 = true := by
  decide +kernel
def t67884 : CertTree := (.advance 5 7 t107279)
theorem t67884_ok : checkTreeNode 11 72 9 [3,7,0,1,0,5,4,0,6,2] [] [] t67884 = true := by
  dsimp only [t67884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107279_ok]
  decide +kernel
def t67883 : CertTree := (.dual 9 [(1,p 0x2a520e29061e39481ca3122082),(3,p 0x1084)] [])
theorem t67883_ok : checkTreeNode 11 72 9 [3,0,6,1,0,5,4,0,8,2] [] [] t67883 = true := by
  decide +kernel
def t67882 : CertTree := (.dual 10003 [(556,p 0x54a4a0524e29261e394818a3122082),(1111,p 0x2a525025271a314814a3122082)] [])
theorem t67882_ok : checkTreeNode 11 72 9 [3,0,6,1,0,5,4,8,0,2] [] [] t67882 = true := by
  decide +kernel
def t67881 : CertTree := (.conflictDup 3 5 5 7)
theorem t67881_ok : checkTreeNode 11 72 9 [3,0,6,1,8,5,4,0,0,2] [] [] t67881 = true := by
  decide +kernel
def t67880 : CertTree := (.advance 5 7 t107278)
theorem t67880_ok : checkTreeNode 11 72 9 [3,8,6,1,0,5,4,0,0,2] [] [] t67880 = true := by
  dsimp only [t67880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107278_ok]
  decide +kernel
def t67879 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394818a3162882),(2,p 0xaaa520e21061e314814a3122082),(2,p 0xa94840d14a40e1882),(1,p 0x525214a50a1082)] [])
theorem t67879_ok : checkTreeNode 11 72 9 [3,0,6,1,0,5,4,0,0,2] [8] [] t67879 = true := by
  decide +kernel
def t67878 : CertTree := (.advance 8 10 t107277)
theorem t67878_ok : checkTreeNode 11 72 9 [3,0,0,1,5,0,4,8,7,2] [] [] t67878 = true := by
  dsimp only [t67878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107277_ok]
  decide +kernel
def t67877 : CertTree := (.dual 9998 [(769,p 0x2a520e290612828941079a3082),(2308,p 0x1084)] [])
theorem t67877_ok : checkTreeNode 11 72 9 [3,0,0,1,5,8,4,0,7,2] [] [] t67877 = true := by
  decide +kernel
def t67876 : CertTree := (.conflictDup 2 4 8 10)
theorem t67876_ok : checkTreeNode 11 72 9 [3,0,8,1,5,0,4,0,7,2] [] [] t67876 = true := by
  decide +kernel
def t67875 : CertTree := (.advance 8 10 t107276)
theorem t67875_ok : checkTreeNode 11 72 9 [3,8,0,1,5,0,4,0,7,2] [] [] t67875 = true := by
  dsimp only [t67875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107276_ok]
  decide +kernel
def t67874 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t67874_ok : checkTreeNode 11 72 9 [3,0,0,1,5,0,4,0,7,2] [8] [] t67874 = true := by
  decide +kernel
def t67873 : CertTree := (.branch false t107272 [(1,t107273),(2,t107274),(5,t107275)])
theorem t67873_ok : checkTreeNode 11 72 9 [3,0,0,1,5,0,4,7,8,2] [] [] t67873 = true := by
  dsimp only [t67873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107272_ok,t107273_ok,t107274_ok,t107275_ok]
  decide +kernel
def t67872 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t67872_ok : checkTreeNode 11 72 9 [3,0,0,1,5,8,4,7,0,2] [] [] t67872 = true := by
  decide +kernel
def t67871 : CertTree := (.dual 10000 [(769,p 0x54a4a0524e448314418818c3162882),(385,p 0x2a525029271e318a18c4122082),(769,p 0x2a525018c60a1082)] [])
theorem t67871_ok : checkTreeNode 11 72 9 [3,0,8,1,5,0,4,7,0,2] [] [] t67871 = true := by
  decide +kernel
def t67870 : CertTree := (.conflictDup 0 2 6 8)
theorem t67870_ok : checkTreeNode 11 72 9 [3,8,0,1,5,0,4,7,0,2] [] [] t67870 = true := by
  decide +kernel
def t67869 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t67869_ok : checkTreeNode 11 72 9 [3,0,0,1,5,0,4,7,0,2] [8] [] t67869 = true := by
  decide +kernel
def t67868 : CertTree := (.conflictDup 0 2 8 10)
theorem t67868_ok : checkTreeNode 11 72 9 [3,7,0,1,5,0,4,0,8,2] [] [] t67868 = true := by
  decide +kernel
def t67867 : CertTree := (.branch false t107268 [(2,t107269),(5,t107270),(8,t107271)])
theorem t67867_ok : checkTreeNode 11 72 9 [3,7,0,1,5,0,4,8,0,2] [] [] t67867 = true := by
  dsimp only [t67867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107268_ok,t107269_ok,t107270_ok,t107271_ok]
  decide +kernel
def t67866 : CertTree := (.dual 10005 [(580,p 0x555290714830a41452083c718830c2),(145,p 0x555290710830841442083c618830c2),(2174,p 0x4a52)] [])
theorem t67866_ok : checkTreeNode 11 72 9 [3,7,0,1,5,8,4,0,0,2] [] [] t67866 = true := by
  decide +kernel
def t67865 : CertTree := (.dual 10001 [(667,p 0xaaa520e4483143188),(666,p 0x55525071e398a),(1334,p 0x1521081a318a)] [])
theorem t67865_ok : checkTreeNode 11 72 9 [3,7,8,1,5,0,4,0,0,2] [] [] t67865 = true := by
  decide +kernel
def t67864 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t67864_ok : checkTreeNode 11 72 9 [3,7,0,1,5,0,4,0,0,2] [8] [] t67864 = true := by
  decide +kernel
def t36332 : CertTree := (.branch false t67895 [(1,t67896),(2,t67897),(4,t67898),(7,t67899)])
theorem t36332_ok : checkTreeNode 11 72 8 [3,0,0,1,0,6,4,0,5,2] [] [] t36332 = true := by
  dsimp only [t36332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67895_ok,t67896_ok,t67897_ok,t67898_ok,t67899_ok]
  decide +kernel
def t36331 : CertTree := (.branch false t67890 [(2,t67891),(4,t67892),(5,t67893),(7,t67894)])
theorem t36331_ok : checkTreeNode 11 72 8 [3,6,0,1,0,0,4,0,5,2] [] [] t36331 = true := by
  dsimp only [t36331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67890_ok,t67891_ok,t67892_ok,t67893_ok,t67894_ok]
  decide +kernel
def t36330 : CertTree := (.branch false t67885 [(1,t67886),(2,t67887),(5,t67888),(8,t67889)])
theorem t36330_ok : checkTreeNode 11 72 8 [3,0,0,1,6,0,4,5,0,2] [] [] t36330 = true := by
  dsimp only [t36330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67885_ok,t67886_ok,t67887_ok,t67888_ok,t67889_ok]
  decide +kernel
def t36329 : CertTree := (.dual 9999 [(769,p 0x3c72905922082),(2308,p 0x2c529048a1082),(769,p 0x1084)] [])
theorem t36329_ok : checkTreeNode 11 72 8 [3,0,0,1,0,5,4,7,6,2] [] [] t36329 = true := by
  decide +kernel
def t36328 : CertTree := (.conflictDup 3 5 8 10)
theorem t36328_ok : checkTreeNode 11 72 8 [3,0,0,1,7,5,4,0,6,2] [] [] t36328 = true := by
  decide +kernel
def t36327 : CertTree := (.conflictDup 2 4 8 10)
theorem t36327_ok : checkTreeNode 11 72 8 [3,0,7,1,0,5,4,0,6,2] [] [] t36327 = true := by
  decide +kernel
def t36326 : CertTree := (.advance 8 10 t67884)
theorem t36326_ok : checkTreeNode 11 72 8 [3,7,0,1,0,5,4,0,6,2] [] [] t36326 = true := by
  dsimp only [t36326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67884_ok]
  decide +kernel
def t36325 : CertTree := (.dual 9999 [(222,p 0x54a41c520c3c729079a3082),(889,p 0x54a41c520c3c72906922082)] [])
theorem t36325_ok : checkTreeNode 11 72 8 [3,0,0,1,0,5,4,0,6,2] [7] [] t36325 = true := by
  decide +kernel
def t36324 : CertTree := (.branch false t67879 [(1,t67880),(4,t67881),(7,t67882),(8,t67883)])
theorem t36324_ok : checkTreeNode 11 72 8 [3,0,6,1,0,5,4,0,0,2] [] [] t36324 = true := by
  dsimp only [t36324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67879_ok,t67880_ok,t67881_ok,t67882_ok,t67883_ok]
  decide +kernel
def t36323 : CertTree := (.branch false t67874 [(1,t67875),(2,t67876),(5,t67877),(7,t67878)])
theorem t36323_ok : checkTreeNode 11 72 8 [3,0,0,1,5,0,4,0,7,2] [] [] t36323 = true := by
  dsimp only [t36323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67874_ok,t67875_ok,t67876_ok,t67877_ok,t67878_ok]
  decide +kernel
def t36322 : CertTree := (.branch false t67869 [(1,t67870),(2,t67871),(5,t67872),(8,t67873)])
theorem t36322_ok : checkTreeNode 11 72 8 [3,0,0,1,5,0,4,7,0,2] [] [] t36322 = true := by
  dsimp only [t36322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67869_ok,t67870_ok,t67871_ok,t67872_ok,t67873_ok]
  decide +kernel
def t36321 : CertTree := (.dual 10005 [(667,p 0xaaa520e290614828a41079e3882),(1000,p 0x29290a1082)] [])
theorem t36321_ok : checkTreeNode 11 72 8 [3,0,0,1,5,7,4,0,0,2] [] [] t36321 = true := by
  decide +kernel
def t36320 : CertTree := (.dual 10003 [(1064,p 0xaaa520e44731439881cc3162882),(213,p 0xaaa520e1cc6162082)] [])
theorem t36320_ok : checkTreeNode 11 72 8 [3,0,7,1,5,0,4,0,0,2] [] [] t36320 = true := by
  decide +kernel
def t36319 : CertTree := (.branch false t67864 [(2,t67865),(5,t67866),(7,t67867),(8,t67868)])
theorem t36319_ok : checkTreeNode 11 72 8 [3,7,0,1,5,0,4,0,0,2] [] [] t36319 = true := by
  dsimp only [t36319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67864_ok,t67865_ok,t67866_ok,t67867_ok,t67868_ok]
  decide +kernel
def t36318 : CertTree := (.dual 8 [(1,p 0x1554a41c88e62863105922082),(1,p 0x2a421034631438a1082)] [])
theorem t36318_ok : checkTreeNode 11 72 8 [3,0,0,1,5,0,4,0,0,2] [7] [] t36318 = true := by
  decide +kernel
def t16799 : CertTree := (.dual 10002 [(313,p 0x133462904922082),(625,p 0x1334629048a1082),(312,p 0x132c529048a1082),(2813,p 0xd2c529048a1082),(312,p 0x631848a1082)] [])
theorem t16799_ok : checkTreeNode 11 72 7 [3,0,0,1,0,0,4,6,5,2] [] [] t16799 = true := by
  decide +kernel
def t16798 : CertTree := (.advance 8 10 t36332)
theorem t16798_ok : checkTreeNode 11 72 7 [3,0,0,1,0,6,4,0,5,2] [] [] t16798 = true := by
  dsimp only [t16798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36332_ok]
  decide +kernel
def t16797 : CertTree := (.conflictDup 3 5 8 10)
theorem t16797_ok : checkTreeNode 11 72 7 [3,0,0,1,6,0,4,0,5,2] [] [] t16797 = true := by
  decide +kernel
def t16796 : CertTree := (.conflictDup 2 4 8 10)
theorem t16796_ok : checkTreeNode 11 72 7 [3,0,6,1,0,0,4,0,5,2] [] [] t16796 = true := by
  decide +kernel
def t16795 : CertTree := (.advance 8 10 t36331)
theorem t16795_ok : checkTreeNode 11 72 7 [3,6,0,1,0,0,4,0,5,2] [] [] t16795 = true := by
  dsimp only [t16795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36331_ok]
  decide +kernel
def t16794 : CertTree := (.dual 9999 [(667,p 0xa9483933c72905962082),(666,p 0xa9483913c72905922082),(1334,p 0x1084)] [])
theorem t16794_ok : checkTreeNode 11 72 7 [3,0,0,1,0,0,4,0,5,2] [6] [] t16794 = true := by
  decide +kernel
def t16793 : CertTree := (.dual 10002 [(313,p 0x133462904922082),(625,p 0x1334629048a1082),(312,p 0x132c529048a1082),(2813,p 0xd2c529048a1082),(312,p 0x631848a1082)] [])
theorem t16793_ok : checkTreeNode 11 72 7 [3,0,0,1,0,0,4,5,6,2] [] [] t16793 = true := by
  decide +kernel
def t16792 : CertTree := (.dual 10001 [(417,p 0xa94940a49c524c4482906922082),(833,p 0xa94940a49c524c3c72905922082),(417,p 0x48a1082)] [])
theorem t16792_ok : checkTreeNode 11 72 7 [3,0,0,1,0,6,4,5,0,2] [] [] t16792 = true := by
  decide +kernel
def t16791 : CertTree := (.advance 3 5 t36330)
theorem t16791_ok : checkTreeNode 11 72 7 [3,0,0,1,6,0,4,5,0,2] [] [] t16791 = true := by
  dsimp only [t16791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36330_ok]
  decide +kernel
def t16790 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t16790_ok : checkTreeNode 11 72 7 [3,0,6,1,0,0,4,5,0,2] [] [] t16790 = true := by
  decide +kernel
def t16789 : CertTree := (.conflictDup 0 2 6 8)
theorem t16789_ok : checkTreeNode 11 72 7 [3,6,0,1,0,0,4,5,0,2] [] [] t16789 = true := by
  decide +kernel
def t16788 : CertTree := (.dual 30 [(1,p 0x1529281493954472906962882),(2,p 0x1529281493913c62905922082),(2,p 0xa94940f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t16788_ok : checkTreeNode 11 72 7 [3,0,0,1,0,0,4,5,0,2] [6] [] t16788 = true := by
  decide +kernel
def t16787 : CertTree := (.branch false t36325 [(1,t36326),(2,t36327),(4,t36328),(7,t36329)])
theorem t16787_ok : checkTreeNode 11 72 7 [3,0,0,1,0,5,4,0,6,2] [] [] t16787 = true := by
  dsimp only [t16787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36325_ok,t36326_ok,t36327_ok,t36328_ok,t36329_ok]
  decide +kernel
def t16786 : CertTree := (.dual 10001 [(417,p 0xa94940a49c524c4482906922082),(833,p 0xa94940a49c524c3c72905922082),(417,p 0x48a1082)] [])
theorem t16786_ok : checkTreeNode 11 72 7 [3,0,0,1,0,5,4,6,0,2] [] [] t16786 = true := by
  decide +kernel
def t16785 : CertTree := (.dual 10000 [(312,p 0xaaa520e290612828941079a3082),(313,p 0xaaa520e250610828841069a3082),(938,p 0x54942048a1082),(156,p 0x54842048a1082),(781,p 0x1521080a1082)] [])
theorem t16785_ok : checkTreeNode 11 72 7 [3,0,0,1,6,5,4,0,0,2] [] [] t16785 = true := by
  decide +kernel
def t16784 : CertTree := (.advance 2 4 t36324)
theorem t16784_ok : checkTreeNode 11 72 7 [3,0,6,1,0,5,4,0,0,2] [] [] t16784 = true := by
  dsimp only [t16784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36324_ok]
  decide +kernel
def t16783 : CertTree := (.conflictDup 0 2 5 7)
theorem t16783_ok : checkTreeNode 11 72 7 [3,6,0,1,0,5,4,0,0,2] [] [] t16783 = true := by
  decide +kernel
def t16782 : CertTree := (.dual 30 [(1,p 0x1554a41c520c4472906962882),(2,p 0x1554a41c420c3c62905922082),(2,p 0x2a521034529038e1882),(1,p 0x525214a50a1082)] [])
theorem t16782_ok : checkTreeNode 11 72 7 [3,0,0,1,0,5,4,0,0,2] [6] [] t16782 = true := by
  decide +kernel
def t16781 : CertTree := (.branch false t36318 [(1,t36319),(2,t36320),(5,t36321),(7,t36322),(8,t36323)])
theorem t16781_ok : checkTreeNode 11 72 7 [3,0,0,1,5,0,4,0,0,2] [] [] t16781 = true := by
  dsimp only [t16781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36318_ok,t36319_ok,t36320_ok,t36321_ok,t36322_ok,t36323_ok]
  decide +kernel
def t5937 : CertTree := (.dual 30 [(1,p 0x155554472906962882),(2,p 0x155513c62905922082),(2,p 0x153cf34529038e1882),(1,p 0x3cd14a50a1082)] [])
theorem t5937_ok : checkTreeNode 11 72 6 [3,0,0,1,0,0,0,0,4,2] [5] [] t5937 = true := by
  decide +kernel
def t5929 : CertTree := (.branch false t16794 [(1,t16795),(2,t16796),(4,t16797),(5,t16798),(7,t16799)])
theorem t5929_ok : checkTreeNode 11 72 6 [3,0,0,1,0,0,4,0,5,2] [] [] t5929 = true := by
  dsimp only [t5929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16794_ok,t16795_ok,t16796_ok,t16797_ok,t16798_ok,t16799_ok]
  decide +kernel
def t5928 : CertTree := (.branch false t16788 [(1,t16789),(2,t16790),(4,t16791),(5,t16792),(8,t16793)])
theorem t5928_ok : checkTreeNode 11 72 6 [3,0,0,1,0,0,4,5,0,2] [] [] t5928 = true := by
  dsimp only [t5928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16788_ok,t16789_ok,t16790_ok,t16791_ok,t16792_ok,t16793_ok]
  decide +kernel
def t5927 : CertTree := (.branch false t16782 [(1,t16783),(2,t16784),(4,t16785),(7,t16786),(8,t16787)])
theorem t5927_ok : checkTreeNode 11 72 6 [3,0,0,1,0,5,4,0,0,2] [] [] t5927 = true := by
  dsimp only [t5927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16782_ok,t16783_ok,t16784_ok,t16785_ok,t16786_ok,t16787_ok]
  decide +kernel
def t5926 : CertTree := (.advance 3 5 t16781)
theorem t5926_ok : checkTreeNode 11 72 6 [3,0,0,1,5,0,4,0,0,2] [] [] t5926 = true := by
  dsimp only [t5926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16781_ok]
  decide +kernel
end Pure11L72
