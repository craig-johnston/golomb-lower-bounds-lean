import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208195 : CertTree := (.conflictDup 2 4 8 11)
theorem t208195_ok : checkTreeNode 12 85 16 [1,2,15,7,9,5,6,13,10,8,4] [] [] t208195 = true := by
  decide +kernel
def t208194 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208194_ok : checkTreeNode 12 85 16 [1,2,0,7,9,5,6,13,10,8,4] [15] [] t208194 = true := by
  decide +kernel
def t201780 : CertTree := (.branch false t208194 [(2,t208195)])
theorem t201780_ok : checkTreeNode 12 85 15 [1,2,0,7,9,5,6,13,10,8,4] [] [] t201780 = true := by
  dsimp only [t201780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208194_ok,t208195_ok]
  decide +kernel
def t187029 : CertTree := (.advance 4 6 t201780)
theorem t187029_ok : checkTreeNode 12 85 14 [1,2,0,7,9,5,6,13,10,8,4] [] [] t187029 = true := by
  dsimp only [t187029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201780_ok]
  decide +kernel
def t187028 : CertTree := (.conflictDup 1 4 8 11)
theorem t187028_ok : checkTreeNode 12 85 14 [1,2,13,7,9,5,6,0,10,8,4] [] [] t187028 = true := by
  decide +kernel
def t187027 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187027_ok : checkTreeNode 12 85 14 [1,2,0,7,9,5,6,0,10,8,4] [13] [] t187027 = true := by
  decide +kernel
def t158933 : CertTree := (.conflictDup 3 5 6 8)
theorem t158933_ok : checkTreeNode 12 85 13 [1,2,0,8,10,5,6,12,7,9,4] [] [] t158933 = true := by
  decide +kernel
def t158932 : CertTree := (.conflictDup 2 4 8 11)
theorem t158932_ok : checkTreeNode 12 85 13 [1,2,12,8,10,5,6,0,7,9,4] [] [] t158932 = true := by
  decide +kernel
def t158931 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158931_ok : checkTreeNode 12 85 13 [1,2,0,8,10,5,6,0,7,9,4] [12] [] t158931 = true := by
  decide +kernel
def t158930 : CertTree := (.branch false t187027 [(2,t187028),(7,t187029)])
theorem t158930_ok : checkTreeNode 12 85 13 [1,2,0,7,9,5,6,0,10,8,4] [] [] t158930 = true := by
  dsimp only [t158930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187027_ok,t187028_ok,t187029_ok]
  decide +kernel
def t119779 : CertTree := (.branch false t158931 [(2,t158932),(7,t158933)])
theorem t119779_ok : checkTreeNode 12 85 12 [1,2,0,8,10,5,6,0,7,9,4] [] [] t119779 = true := by
  dsimp only [t119779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158931_ok,t158932_ok,t158933_ok]
  decide +kernel
def t119778 : CertTree := (.advance 9 11 t158930)
theorem t119778_ok : checkTreeNode 12 85 12 [1,2,0,7,9,5,6,0,10,8,4] [] [] t119778 = true := by
  dsimp only [t119778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158930_ok]
  decide +kernel
def t82216 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t82216_ok : checkTreeNode 12 85 11 [1,2,0,0,9,5,6,10,7,8,4] [] [] t82216 = true := by
  decide +kernel
def t82215 : CertTree := (.conflictDup 3 5 8 11)
theorem t82215_ok : checkTreeNode 12 85 11 [1,2,0,10,9,5,6,0,7,8,4] [] [] t82215 = true := by
  decide +kernel
def t82214 : CertTree := (.conflictDup 1 3 9 11)
theorem t82214_ok : checkTreeNode 12 85 11 [1,2,10,0,9,5,6,0,7,8,4] [] [] t82214 = true := by
  decide +kernel
def t82213 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t82213_ok : checkTreeNode 12 85 11 [1,2,0,0,9,5,6,0,7,8,4] [10] [] t82213 = true := by
  decide +kernel
def t82212 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t82212_ok : checkTreeNode 12 85 11 [1,2,0,9,0,5,6,10,7,8,4] [] [] t82212 = true := by
  decide +kernel
def t82211 : CertTree := (.conflictDup 3 5 8 11)
theorem t82211_ok : checkTreeNode 12 85 11 [1,2,0,9,10,5,6,0,7,8,4] [] [] t82211 = true := by
  decide +kernel
def t82210 : CertTree := (.conflictDup 1 3 9 11)
theorem t82210_ok : checkTreeNode 12 85 11 [1,2,10,9,0,5,6,0,7,8,4] [] [] t82210 = true := by
  decide +kernel
def t82209 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t82209_ok : checkTreeNode 12 85 11 [1,2,0,9,0,5,6,0,7,8,4] [10] [] t82209 = true := by
  decide +kernel
def t82208 : CertTree := (.conflictDup 3 5 8 10)
theorem t82208_ok : checkTreeNode 12 85 11 [1,2,0,9,8,5,6,0,7,10,4] [] [] t82208 = true := by
  decide +kernel
def t82207 : CertTree := (.conflictDup 3 5 7 9)
theorem t82207_ok : checkTreeNode 12 85 11 [1,2,0,9,8,5,6,10,7,0,4] [] [] t82207 = true := by
  decide +kernel
def t82206 : CertTree := (.conflictDup 2 4 4 7)
theorem t82206_ok : checkTreeNode 12 85 11 [1,2,10,9,8,5,6,0,7,0,4] [] [] t82206 = true := by
  decide +kernel
def t82205 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t82205_ok : checkTreeNode 12 85 11 [1,2,0,9,8,5,6,0,7,0,4] [10] [] t82205 = true := by
  decide +kernel
def t82204 : CertTree := (.conflictDup 6 8 8 10)
theorem t82204_ok : checkTreeNode 12 85 11 [1,2,0,8,0,5,6,10,7,9,4] [] [] t82204 = true := by
  decide +kernel
def t82203 : CertTree := (.advance 5 7 t119779)
theorem t82203_ok : checkTreeNode 12 85 11 [1,2,0,8,10,5,6,0,7,9,4] [] [] t82203 = true := by
  dsimp only [t82203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119779_ok]
  decide +kernel
def t82202 : CertTree := (.conflictDup 0 3 9 11)
theorem t82202_ok : checkTreeNode 12 85 11 [1,2,10,8,0,5,6,0,7,9,4] [] [] t82202 = true := by
  decide +kernel
def t82201 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t82201_ok : checkTreeNode 12 85 11 [1,2,0,8,0,5,6,0,7,9,4] [10] [] t82201 = true := by
  decide +kernel
def t82200 : CertTree := (.conflictDup 4 6 9 11)
theorem t82200_ok : checkTreeNode 12 85 11 [1,2,0,8,9,5,6,0,7,10,4] [] [] t82200 = true := by
  decide +kernel
def t82199 : CertTree := (.conflictDup 3 5 7 9)
theorem t82199_ok : checkTreeNode 12 85 11 [1,2,0,8,9,5,6,10,7,0,4] [] [] t82199 = true := by
  decide +kernel
def t82198 : CertTree := (.conflictDup 1 4 4 7)
theorem t82198_ok : checkTreeNode 12 85 11 [1,2,10,8,9,5,6,0,7,0,4] [] [] t82198 = true := by
  decide +kernel
def t82197 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t82197_ok : checkTreeNode 12 85 11 [1,2,0,8,9,5,6,0,7,0,4] [10] [] t82197 = true := by
  decide +kernel
def t82196 : CertTree := (.conflictDup 5 8 8 10)
theorem t82196_ok : checkTreeNode 12 85 11 [1,2,0,0,9,5,6,7,10,8,4] [] [] t82196 = true := by
  decide +kernel
def t82195 : CertTree := (.dual 9997 [(256,p 0x172d2816938b4984a4a3c718838c2),(513,p 0x172d2816938b4984a4a34618830c2)] [])
theorem t82195_ok : checkTreeNode 12 85 11 [1,2,0,10,9,5,6,7,0,8,4] [] [] t82195 = true := by
  decide +kernel
def t82194 : CertTree := (.conflictDup 1 3 9 11)
theorem t82194_ok : checkTreeNode 12 85 11 [1,2,10,0,9,5,6,7,0,8,4] [] [] t82194 = true := by
  decide +kernel
def t82193 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t82193_ok : checkTreeNode 12 85 11 [1,2,0,0,9,5,6,7,0,8,4] [10] [] t82193 = true := by
  decide +kernel
def t82192 : CertTree := (.conflictDup 5 8 8 10)
theorem t82192_ok : checkTreeNode 12 85 11 [1,2,0,9,0,5,6,7,10,8,4] [] [] t82192 = true := by
  decide +kernel
def t82191 : CertTree := (.dual 9997 [(256,p 0x172d2816938b4984a4a3c718838c2),(513,p 0x172d2816938b4984a4a34618830c2)] [])
theorem t82191_ok : checkTreeNode 12 85 11 [1,2,0,9,10,5,6,7,0,8,4] [] [] t82191 = true := by
  decide +kernel
def t82190 : CertTree := (.conflictDup 1 3 9 11)
theorem t82190_ok : checkTreeNode 12 85 11 [1,2,10,9,0,5,6,7,0,8,4] [] [] t82190 = true := by
  decide +kernel
def t82189 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t82189_ok : checkTreeNode 12 85 11 [1,2,0,9,0,5,6,7,0,8,4] [10] [] t82189 = true := by
  decide +kernel
def t82188 : CertTree := (.conflictDup 5 8 8 11)
theorem t82188_ok : checkTreeNode 12 85 11 [1,2,0,0,7,5,6,10,8,9,4] [] [] t82188 = true := by
  decide +kernel
def t82187 : CertTree := (.conflictDup 3 5 8 10)
theorem t82187_ok : checkTreeNode 12 85 11 [1,2,0,10,7,5,6,0,8,9,4] [] [] t82187 = true := by
  decide +kernel
def t82186 : CertTree := (.conflictDup 0 3 9 11)
theorem t82186_ok : checkTreeNode 12 85 11 [1,2,10,0,7,5,6,0,8,9,4] [] [] t82186 = true := by
  decide +kernel
def t82185 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t82185_ok : checkTreeNode 12 85 11 [1,2,0,0,7,5,6,0,8,9,4] [10] [] t82185 = true := by
  decide +kernel
def t82184 : CertTree := (.conflictDup 5 8 8 11)
theorem t82184_ok : checkTreeNode 12 85 11 [1,2,0,7,0,5,6,10,9,8,4] [] [] t82184 = true := by
  decide +kernel
def t82183 : CertTree := (.conflictDup 4 7 8 11)
theorem t82183_ok : checkTreeNode 12 85 11 [1,2,0,7,10,5,6,0,9,8,4] [] [] t82183 = true := by
  decide +kernel
def t82182 : CertTree := (.conflictDup 1 3 9 11)
theorem t82182_ok : checkTreeNode 12 85 11 [1,2,10,7,0,5,6,0,9,8,4] [] [] t82182 = true := by
  decide +kernel
def t82181 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t82181_ok : checkTreeNode 12 85 11 [1,2,0,7,0,5,6,0,9,8,4] [10] [] t82181 = true := by
  decide +kernel
def t82180 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t82180_ok : checkTreeNode 12 85 11 [1,2,0,7,0,5,6,9,10,8,4] [] [] t82180 = true := by
  decide +kernel
def t82179 : CertTree := (.conflictDup 4 6 6 8)
theorem t82179_ok : checkTreeNode 12 85 11 [1,2,0,7,10,5,6,9,0,8,4] [] [] t82179 = true := by
  decide +kernel
def t82178 : CertTree := (.conflictDup 1 3 9 11)
theorem t82178_ok : checkTreeNode 12 85 11 [1,2,10,7,0,5,6,9,0,8,4] [] [] t82178 = true := by
  decide +kernel
def t82177 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t82177_ok : checkTreeNode 12 85 11 [1,2,0,7,0,5,6,9,0,8,4] [10] [] t82177 = true := by
  decide +kernel
def t82176 : CertTree := (.advance 5 7 t119778)
theorem t82176_ok : checkTreeNode 12 85 11 [1,2,0,7,9,5,6,0,10,8,4] [] [] t82176 = true := by
  dsimp only [t82176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119778_ok]
  decide +kernel
def t82175 : CertTree := (.conflictDup 3 5 6 8)
theorem t82175_ok : checkTreeNode 12 85 11 [1,2,0,7,9,5,6,10,0,8,4] [] [] t82175 = true := by
  decide +kernel
def t82174 : CertTree := (.conflictDup 1 3 9 11)
theorem t82174_ok : checkTreeNode 12 85 11 [1,2,10,7,9,5,6,0,0,8,4] [] [] t82174 = true := by
  decide +kernel
def t82173 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t82173_ok : checkTreeNode 12 85 11 [1,2,0,7,9,5,6,0,0,8,4] [10] [] t82173 = true := by
  decide +kernel
def t82172 : CertTree := (.conflictDup 5 8 8 11)
theorem t82172_ok : checkTreeNode 12 85 11 [1,2,0,7,0,5,6,10,8,9,4] [] [] t82172 = true := by
  decide +kernel
def t82171 : CertTree := (.conflictDup 4 7 8 11)
theorem t82171_ok : checkTreeNode 12 85 11 [1,2,0,7,10,5,6,0,8,9,4] [] [] t82171 = true := by
  decide +kernel
def t82170 : CertTree := (.conflictDup 0 3 9 11)
theorem t82170_ok : checkTreeNode 12 85 11 [1,2,10,7,0,5,6,0,8,9,4] [] [] t82170 = true := by
  decide +kernel
def t82169 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t82169_ok : checkTreeNode 12 85 11 [1,2,0,7,0,5,6,0,8,9,4] [10] [] t82169 = true := by
  decide +kernel
def t82168 : CertTree := (.conflictDup 5 8 8 10)
theorem t82168_ok : checkTreeNode 12 85 11 [1,2,0,7,0,5,6,8,10,9,4] [] [] t82168 = true := by
  decide +kernel
def t82167 : CertTree := (.dual 12 [(1,p 0x172d2816938a4984a4a34618830c2)] [])
theorem t82167_ok : checkTreeNode 12 85 11 [1,2,0,7,10,5,6,8,0,9,4] [] [] t82167 = true := by
  decide +kernel
def t82166 : CertTree := (.conflictDup 0 3 9 11)
theorem t82166_ok : checkTreeNode 12 85 11 [1,2,10,7,0,5,6,8,0,9,4] [] [] t82166 = true := by
  decide +kernel
def t82165 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t82165_ok : checkTreeNode 12 85 11 [1,2,0,7,0,5,6,8,0,9,4] [10] [] t82165 = true := by
  decide +kernel
def t46413 : CertTree := (.conflictDup 6 8 8 10)
theorem t46413_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,6,9,7,8,4] [] [] t46413 = true := by
  decide +kernel
def t46412 : CertTree := (.branch false t82213 [(2,t82214),(3,t82215),(7,t82216)])
theorem t46412_ok : checkTreeNode 12 85 10 [1,2,0,0,9,5,6,0,7,8,4] [] [] t46412 = true := by
  dsimp only [t46412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82213_ok,t82214_ok,t82215_ok,t82216_ok]
  decide +kernel
def t46411 : CertTree := (.branch false t82209 [(2,t82210),(4,t82211),(7,t82212)])
theorem t46411_ok : checkTreeNode 12 85 10 [1,2,0,9,0,5,6,0,7,8,4] [] [] t46411 = true := by
  dsimp only [t46411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82209_ok,t82210_ok,t82211_ok,t82212_ok]
  decide +kernel
def t46410 : CertTree := (.conflictDup 0 3 9 11)
theorem t46410_ok : checkTreeNode 12 85 10 [1,2,9,0,0,5,6,0,7,8,4] [] [] t46410 = true := by
  decide +kernel
def t46409 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t46409_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,6,0,7,8,4] [9] [] t46409 = true := by
  decide +kernel
def t46408 : CertTree := (.conflictDup 4 6 9 11)
theorem t46408_ok : checkTreeNode 12 85 10 [1,2,0,0,8,5,6,0,7,9,4] [] [] t46408 = true := by
  decide +kernel
def t46407 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t46407_ok : checkTreeNode 12 85 10 [1,2,0,0,8,5,6,9,7,0,4] [] [] t46407 = true := by
  decide +kernel
def t46406 : CertTree := (.branch false t82205 [(2,t82206),(7,t82207),(9,t82208)])
theorem t46406_ok : checkTreeNode 12 85 10 [1,2,0,9,8,5,6,0,7,0,4] [] [] t46406 = true := by
  dsimp only [t46406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82205_ok,t82206_ok,t82207_ok,t82208_ok]
  decide +kernel
def t46405 : CertTree := (.conflictDup 1 3 5 7)
theorem t46405_ok : checkTreeNode 12 85 10 [1,2,9,0,8,5,6,0,7,0,4] [] [] t46405 = true := by
  decide +kernel
def t46404 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t46404_ok : checkTreeNode 12 85 10 [1,2,0,0,8,5,6,0,7,0,4] [9] [] t46404 = true := by
  decide +kernel
def t46403 : CertTree := (.branch false t82201 [(2,t82202),(4,t82203),(7,t82204)])
theorem t46403_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,6,0,7,9,4] [] [] t46403 = true := by
  dsimp only [t46403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82201_ok,t82202_ok,t82203_ok,t82204_ok]
  decide +kernel
def t46402 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t46402_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,6,9,7,0,4] [] [] t46402 = true := by
  decide +kernel
def t46401 : CertTree := (.branch false t82197 [(2,t82198),(7,t82199),(9,t82200)])
theorem t46401_ok : checkTreeNode 12 85 10 [1,2,0,8,9,5,6,0,7,0,4] [] [] t46401 = true := by
  dsimp only [t46401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82197_ok,t82198_ok,t82199_ok,t82200_ok]
  decide +kernel
def t46400 : CertTree := (.conflictDup 1 3 5 7)
theorem t46400_ok : checkTreeNode 12 85 10 [1,2,9,8,0,5,6,0,7,0,4] [] [] t46400 = true := by
  decide +kernel
def t46399 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t46399_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,6,0,7,0,4] [9] [] t46399 = true := by
  decide +kernel
def t46398 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t46398_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,6,7,9,8,4] [] [] t46398 = true := by
  decide +kernel
def t46397 : CertTree := (.branch false t82193 [(2,t82194),(3,t82195),(8,t82196)])
theorem t46397_ok : checkTreeNode 12 85 10 [1,2,0,0,9,5,6,7,0,8,4] [] [] t46397 = true := by
  dsimp only [t46397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82193_ok,t82194_ok,t82195_ok,t82196_ok]
  decide +kernel
def t46396 : CertTree := (.branch false t82189 [(2,t82190),(4,t82191),(8,t82192)])
theorem t46396_ok : checkTreeNode 12 85 10 [1,2,0,9,0,5,6,7,0,8,4] [] [] t46396 = true := by
  dsimp only [t46396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82189_ok,t82190_ok,t82191_ok,t82192_ok]
  decide +kernel
def t46395 : CertTree := (.conflictDup 0 3 9 11)
theorem t46395_ok : checkTreeNode 12 85 10 [1,2,9,0,0,5,6,7,0,8,4] [] [] t46395 = true := by
  decide +kernel
def t46394 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t46394_ok : checkTreeNode 12 85 10 [1,2,0,0,0,5,6,7,0,8,4] [9] [] t46394 = true := by
  decide +kernel
def t46393 : CertTree := (.conflictDup 6 8 9 11)
theorem t46393_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,6,7,0,9,4] [] [] t46393 = true := by
  decide +kernel
def t46392 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t46392_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,6,7,9,0,4] [] [] t46392 = true := by
  decide +kernel
def t46391 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t46391_ok : checkTreeNode 12 85 10 [1,2,0,8,9,5,6,7,0,0,4] [] [] t46391 = true := by
  decide +kernel
def t46390 : CertTree := (.conflictDup 1 3 5 7)
theorem t46390_ok : checkTreeNode 12 85 10 [1,2,9,8,0,5,6,7,0,0,4] [] [] t46390 = true := by
  decide +kernel
def t46389 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t46389_ok : checkTreeNode 12 85 10 [1,2,0,8,0,5,6,7,0,0,4] [9] [] t46389 = true := by
  decide +kernel
def t46388 : CertTree := (.branch false t82185 [(2,t82186),(3,t82187),(7,t82188)])
theorem t46388_ok : checkTreeNode 12 85 10 [1,2,0,0,7,5,6,0,8,9,4] [] [] t46388 = true := by
  dsimp only [t46388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82185_ok,t82186_ok,t82187_ok,t82188_ok]
  decide +kernel
def t46387 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t46387_ok : checkTreeNode 12 85 10 [1,2,0,0,7,5,6,9,8,0,4] [] [] t46387 = true := by
  decide +kernel
def t46386 : CertTree := (.dual 10005 [(333,p 0xb96a4972d071683094144a083c718838c2),(334,p 0xb96a4972d0714830941442083c718838c2)] [])
theorem t46386_ok : checkTreeNode 12 85 10 [1,2,0,9,7,5,6,0,8,0,4] [] [] t46386 = true := by
  decide +kernel
def t46385 : CertTree := (.conflictDup 1 3 5 7)
theorem t46385_ok : checkTreeNode 12 85 10 [1,2,9,0,7,5,6,0,8,0,4] [] [] t46385 = true := by
  decide +kernel
def t46384 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t46384_ok : checkTreeNode 12 85 10 [1,2,0,0,7,5,6,0,8,0,4] [9] [] t46384 = true := by
  decide +kernel
def t46383 : CertTree := (.branch false t82181 [(2,t82182),(4,t82183),(7,t82184)])
theorem t46383_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,6,0,9,8,4] [] [] t46383 = true := by
  dsimp only [t46383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82181_ok,t82182_ok,t82183_ok,t82184_ok]
  decide +kernel
def t46382 : CertTree := (.branch false t82177 [(2,t82178),(4,t82179),(8,t82180)])
theorem t46382_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,6,9,0,8,4] [] [] t46382 = true := by
  dsimp only [t46382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82177_ok,t82178_ok,t82179_ok,t82180_ok]
  decide +kernel
def t46381 : CertTree := (.branch false t82173 [(2,t82174),(7,t82175),(8,t82176)])
theorem t46381_ok : checkTreeNode 12 85 10 [1,2,0,7,9,5,6,0,0,8,4] [] [] t46381 = true := by
  dsimp only [t46381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82173_ok,t82174_ok,t82175_ok,t82176_ok]
  decide +kernel
def t46380 : CertTree := (.conflictDup 0 3 9 11)
theorem t46380_ok : checkTreeNode 12 85 10 [1,2,9,7,0,5,6,0,0,8,4] [] [] t46380 = true := by
  decide +kernel
def t46379 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t46379_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,6,0,0,8,4] [9] [] t46379 = true := by
  decide +kernel
def t46378 : CertTree := (.branch false t82169 [(2,t82170),(4,t82171),(7,t82172)])
theorem t46378_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,6,0,8,9,4] [] [] t46378 = true := by
  dsimp only [t46378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82169_ok,t82170_ok,t82171_ok,t82172_ok]
  decide +kernel
def t46377 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t46377_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,6,9,8,0,4] [] [] t46377 = true := by
  decide +kernel
def t46376 : CertTree := (.dual 10005 [(333,p 0xb96a4972d071683094144a083c718838c2),(334,p 0xb96a4972d0714830941442083c718838c2)] [])
theorem t46376_ok : checkTreeNode 12 85 10 [1,2,0,7,9,5,6,0,8,0,4] [] [] t46376 = true := by
  decide +kernel
def t46375 : CertTree := (.conflictDup 1 3 5 7)
theorem t46375_ok : checkTreeNode 12 85 10 [1,2,9,7,0,5,6,0,8,0,4] [] [] t46375 = true := by
  decide +kernel
def t46374 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t46374_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,6,0,8,0,4] [9] [] t46374 = true := by
  decide +kernel
def t46373 : CertTree := (.branch false t82165 [(2,t82166),(4,t82167),(8,t82168)])
theorem t46373_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,6,8,0,9,4] [] [] t46373 = true := by
  dsimp only [t46373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82165_ok,t82166_ok,t82167_ok,t82168_ok]
  decide +kernel
def t46372 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t46372_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,6,8,9,0,4] [] [] t46372 = true := by
  decide +kernel
def t46371 : CertTree := (.conflictDup 4 6 6 8)
theorem t46371_ok : checkTreeNode 12 85 10 [1,2,0,7,9,5,6,8,0,0,4] [] [] t46371 = true := by
  decide +kernel
def t46370 : CertTree := (.conflictDup 0 4 5 8)
theorem t46370_ok : checkTreeNode 12 85 10 [1,2,9,7,0,5,6,8,0,0,4] [] [] t46370 = true := by
  decide +kernel
def t46369 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t46369_ok : checkTreeNode 12 85 10 [1,2,0,7,0,5,6,8,0,0,4] [9] [] t46369 = true := by
  decide +kernel
def t23588 : CertTree := (.branch false t46409 [(2,t46410),(3,t46411),(4,t46412),(7,t46413)])
theorem t23588_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,6,0,7,8,4] [] [] t23588 = true := by
  dsimp only [t23588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46409_ok,t46410_ok,t46411_ok,t46412_ok,t46413_ok]
  decide +kernel
def t23587 : CertTree := (.dual 10000 [(171,p 0x172d4916a40b51c5a8c4cf34618830c2),(342,p 0x5cb5245a9044d24418820c2),(940,p 0x5cb5245a903cd24418820c2),(85,p 0x2e52923491c318818c2),(342,p 0xa528314a)] [])
theorem t23587_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,6,8,7,0,4] [] [] t23587 = true := by
  decide +kernel
def t23586 : CertTree := (.branch false t46404 [(2,t46405),(3,t46406),(7,t46407),(9,t46408)])
theorem t23586_ok : checkTreeNode 12 85 9 [1,2,0,0,8,5,6,0,7,0,4] [] [] t23586 = true := by
  dsimp only [t23586, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46404_ok,t46405_ok,t46406_ok,t46407_ok,t46408_ok]
  decide +kernel
def t23585 : CertTree := (.branch false t46399 [(2,t46400),(4,t46401),(7,t46402),(9,t46403)])
theorem t23585_ok : checkTreeNode 12 85 9 [1,2,0,8,0,5,6,0,7,0,4] [] [] t23585 = true := by
  dsimp only [t23585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46399_ok,t46400_ok,t46401_ok,t46402_ok,t46403_ok]
  decide +kernel
def t23584 : CertTree := (.conflictDup 0 3 5 7)
theorem t23584_ok : checkTreeNode 12 85 9 [1,2,8,0,0,5,6,0,7,0,4] [] [] t23584 = true := by
  decide +kernel
def t23583 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t23583_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,6,0,7,0,4] [8] [] t23583 = true := by
  decide +kernel
def t23582 : CertTree := (.branch false t46394 [(2,t46395),(3,t46396),(4,t46397),(8,t46398)])
theorem t23582_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,6,7,0,8,4] [] [] t23582 = true := by
  dsimp only [t23582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46394_ok,t46395_ok,t46396_ok,t46397_ok,t46398_ok]
  decide +kernel
def t23581 : CertTree := (.dual 10000 [(171,p 0x172d4916a40b51c5a8c4cf34618830c2),(342,p 0x5cb5245a9044d24418820c2),(940,p 0x5cb5245a903cd24418820c2),(85,p 0x2e52923491c318818c2),(342,p 0xa528314a)] [])
theorem t23581_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,6,7,8,0,4] [] [] t23581 = true := by
  decide +kernel
def t23580 : CertTree := (.conflictDup 4 6 6 8)
theorem t23580_ok : checkTreeNode 12 85 9 [1,2,0,0,8,5,6,7,0,0,4] [] [] t23580 = true := by
  decide +kernel
def t23579 : CertTree := (.branch false t46389 [(2,t46390),(4,t46391),(8,t46392),(9,t46393)])
theorem t23579_ok : checkTreeNode 12 85 9 [1,2,0,8,0,5,6,7,0,0,4] [] [] t23579 = true := by
  dsimp only [t23579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46389_ok,t46390_ok,t46391_ok,t46392_ok,t46393_ok]
  decide +kernel
def t23578 : CertTree := (.conflictDup 0 3 5 7)
theorem t23578_ok : checkTreeNode 12 85 9 [1,2,8,0,0,5,6,7,0,0,4] [] [] t23578 = true := by
  decide +kernel
def t23577 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t23577_ok : checkTreeNode 12 85 9 [1,2,0,0,0,5,6,7,0,0,4] [8] [] t23577 = true := by
  decide +kernel
def t23576 : CertTree := (.conflictDup 4 6 9 11)
theorem t23576_ok : checkTreeNode 12 85 9 [1,2,0,0,7,5,6,0,0,8,4] [] [] t23576 = true := by
  decide +kernel
def t23575 : CertTree := (.branch false t46384 [(2,t46385),(3,t46386),(7,t46387),(9,t46388)])
theorem t23575_ok : checkTreeNode 12 85 9 [1,2,0,0,7,5,6,0,8,0,4] [] [] t23575 = true := by
  dsimp only [t23575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46384_ok,t46385_ok,t46386_ok,t46387_ok,t46388_ok]
  decide +kernel
def t23574 : CertTree := (.dual 10006 [(556,p 0x175cb4a05a4e292612929134618830c2),(1111,p 0x2ea92940b1c318818c2)] [])
theorem t23574_ok : checkTreeNode 12 85 9 [1,2,0,0,7,5,6,8,0,0,4] [] [] t23574 = true := by
  decide +kernel
def t23573 : CertTree := (.dual 10003 [(370,p 0x175d72d0714830941442083c718838c2),(371,p 0x175d72d07128309414420834618830c2),(1481,p 0x2a4a52)] [])
theorem t23573_ok : checkTreeNode 12 85 9 [1,2,0,8,7,5,6,0,0,0,4] [] [] t23573 = true := by
  decide +kernel
def t23572 : CertTree := (.conflictDup 0 3 5 7)
theorem t23572_ok : checkTreeNode 12 85 9 [1,2,8,0,7,5,6,0,0,0,4] [] [] t23572 = true := by
  decide +kernel
def t23571 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250610828f34518828c2),(1,p 0x175d7250710830d2c418820c2),(2,p 0x175d7210710830d24418820c2),(3,p 0xbae890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t23571_ok : checkTreeNode 12 85 9 [1,2,0,0,7,5,6,0,0,0,4] [8] [] t23571 = true := by
  decide +kernel
def t23570 : CertTree := (.branch false t46379 [(2,t46380),(4,t46381),(7,t46382),(8,t46383)])
theorem t23570_ok : checkTreeNode 12 85 9 [1,2,0,7,0,5,6,0,0,8,4] [] [] t23570 = true := by
  dsimp only [t23570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46379_ok,t46380_ok,t46381_ok,t46382_ok,t46383_ok]
  decide +kernel
def t23569 : CertTree := (.branch false t46374 [(2,t46375),(4,t46376),(7,t46377),(9,t46378)])
theorem t23569_ok : checkTreeNode 12 85 9 [1,2,0,7,0,5,6,0,8,0,4] [] [] t23569 = true := by
  dsimp only [t23569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46374_ok,t46375_ok,t46376_ok,t46377_ok,t46378_ok]
  decide +kernel
def t23568 : CertTree := (.branch false t46369 [(2,t46370),(4,t46371),(8,t46372),(9,t46373)])
theorem t23568_ok : checkTreeNode 12 85 9 [1,2,0,7,0,5,6,8,0,0,4] [] [] t23568 = true := by
  dsimp only [t23568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46369_ok,t46370_ok,t46371_ok,t46372_ok,t46373_ok]
  decide +kernel
def t23567 : CertTree := (.dual 10003 [(370,p 0x175d72d0714830941442083c718838c2),(371,p 0x175d72d07128309414420834618830c2),(1481,p 0x2a4a52)] [])
theorem t23567_ok : checkTreeNode 12 85 9 [1,2,0,7,8,5,6,0,0,0,4] [] [] t23567 = true := by
  decide +kernel
def t23566 : CertTree := (.conflictDup 0 3 5 7)
theorem t23566_ok : checkTreeNode 12 85 9 [1,2,8,7,0,5,6,0,0,0,4] [] [] t23566 = true := by
  decide +kernel
def t23565 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t23565_ok : checkTreeNode 12 85 9 [1,2,0,7,0,5,6,0,0,0,4] [8] [] t23565 = true := by
  decide +kernel
def t11315 : CertTree := (.conflictDup 5 7 9 11)
theorem t11315_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,6,0,0,7,4] [] [] t11315 = true := by
  decide +kernel
def t11314 : CertTree := (.branch false t23583 [(2,t23584),(3,t23585),(4,t23586),(7,t23587),(9,t23588)])
theorem t11314_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,6,0,7,0,4] [] [] t11314 = true := by
  dsimp only [t11314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23583_ok,t23584_ok,t23585_ok,t23586_ok,t23587_ok,t23588_ok]
  decide +kernel
def t11313 : CertTree := (.branch false t23577 [(2,t23578),(3,t23579),(4,t23580),(8,t23581),(9,t23582)])
theorem t11313_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,6,7,0,0,4] [] [] t11313 = true := by
  dsimp only [t11313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23577_ok,t23578_ok,t23579_ok,t23580_ok,t23581_ok,t23582_ok]
  decide +kernel
def t11312 : CertTree := (.branch false t23571 [(2,t23572),(3,t23573),(7,t23574),(8,t23575),(9,t23576)])
theorem t11312_ok : checkTreeNode 12 85 8 [1,2,0,0,7,5,6,0,0,0,4] [] [] t11312 = true := by
  dsimp only [t11312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23571_ok,t23572_ok,t23573_ok,t23574_ok,t23575_ok,t23576_ok]
  decide +kernel
def t11311 : CertTree := (.branch false t23565 [(2,t23566),(4,t23567),(7,t23568),(8,t23569),(9,t23570)])
theorem t11311_ok : checkTreeNode 12 85 8 [1,2,0,7,0,5,6,0,0,0,4] [] [] t11311 = true := by
  dsimp only [t11311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23565_ok,t23566_ok,t23567_ok,t23568_ok,t23569_ok,t23570_ok]
  decide +kernel
def t11310 : CertTree := (.dual 10001 [(1667,p 0x2eba6420e21061e58841842082102),(1666,p 0x5d321081a2108)] [])
theorem t11310_ok : checkTreeNode 12 85 8 [1,2,7,0,0,5,6,0,0,0,4] [] [] t11310 = true := by
  decide +kernel
def t11309 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f34518828c2),(1,p 0x5d75c941c420c3cd2c418820c2),(2,p 0x5d75c841c420c3cd24418820c2),(3,p 0x2eba2420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t11309_ok : checkTreeNode 12 85 8 [1,2,0,0,0,5,6,0,0,0,4] [7] [] t11309 = true := by
  decide +kernel
def t4568 : CertTree := (.branch false t11309 [(2,t11310),(3,t11311),(4,t11312),(7,t11313),(8,t11314),(9,t11315)])
theorem t4568_ok : checkTreeNode 12 85 7 [1,2,0,0,0,5,6,0,0,0,4] [] [] t4568 = true := by
  dsimp only [t4568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11309_ok,t11310_ok,t11311_ok,t11312_ok,t11313_ok,t11314_ok,t11315_ok]
  decide +kernel
end Pure12L85
