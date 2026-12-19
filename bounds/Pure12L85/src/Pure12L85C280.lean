import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t205000 : CertTree := (.conflictDup 3 6 7 9)
theorem t205000_ok : checkTreeNode 12 85 15 [1,10,0,3,5,12,4,14,6,7,2] [] [] t205000 = true := by
  decide +kernel
def t204999 : CertTree := (.conflictDup 2 4 4 6)
theorem t204999_ok : checkTreeNode 12 85 15 [1,10,14,3,5,12,4,0,6,7,2] [] [] t204999 = true := by
  decide +kernel
def t204998 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t204998_ok : checkTreeNode 12 85 15 [1,10,0,3,5,12,4,0,6,7,2] [14] [] t204998 = true := by
  decide +kernel
def t194036 : CertTree := (.conflictDup 1 4 8 11)
theorem t194036_ok : checkTreeNode 12 85 14 [1,11,7,3,0,5,4,0,13,6,2] [] [] t194036 = true := by
  decide +kernel
def t194035 : CertTree := (.conflictDup 0 4 5 8)
theorem t194035_ok : checkTreeNode 12 85 14 [1,11,7,3,0,5,4,13,0,6,2] [] [] t194035 = true := by
  decide +kernel
def t194034 : CertTree := (.conflictDup 0 4 4 7)
theorem t194034_ok : checkTreeNode 12 85 14 [1,11,7,3,13,5,4,0,0,6,2] [] [] t194034 = true := by
  decide +kernel
def t194033 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t194033_ok : checkTreeNode 12 85 14 [1,11,7,3,0,5,4,0,0,6,2] [13] [] t194033 = true := by
  decide +kernel
def t194032 : CertTree := (.branch false t204998 [(2,t204999),(7,t205000)])
theorem t194032_ok : checkTreeNode 12 85 14 [1,10,0,3,5,12,4,0,6,7,2] [] [] t194032 = true := by
  dsimp only [t194032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204998_ok,t204999_ok,t205000_ok]
  decide +kernel
def t172297 : CertTree := (.conflictDup 5 8 8 10)
theorem t172297_ok : checkTreeNode 12 85 13 [1,6,0,3,0,11,4,5,12,8,2] [] [] t172297 = true := by
  decide +kernel
def t172296 : CertTree := (.conflictDup 3 5 5 7)
theorem t172296_ok : checkTreeNode 12 85 13 [1,6,0,3,12,11,4,5,0,8,2] [] [] t172296 = true := by
  decide +kernel
def t172295 : CertTree := (.conflictDup 2 4 5 7)
theorem t172295_ok : checkTreeNode 12 85 13 [1,6,12,3,0,11,4,5,0,8,2] [] [] t172295 = true := by
  decide +kernel
def t172294 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t172294_ok : checkTreeNode 12 85 13 [1,6,0,3,0,11,4,5,0,8,2] [12] [] t172294 = true := by
  decide +kernel
def t172293 : CertTree := (.conflictDup 1 4 8 10)
theorem t172293_ok : checkTreeNode 12 85 13 [1,6,11,3,0,0,4,5,12,8,2] [] [] t172293 = true := by
  decide +kernel
def t172292 : CertTree := (.conflictDup 0 4 5 8)
theorem t172292_ok : checkTreeNode 12 85 13 [1,6,11,3,0,12,4,5,0,8,2] [] [] t172292 = true := by
  decide +kernel
def t172291 : CertTree := (.dual 10000 [(556,p 0xb96940b49c89062883103186),(555,p 0x5cb4a05a4e4483143988)] [])
theorem t172291_ok : checkTreeNode 12 85 13 [1,6,11,3,12,0,4,5,0,8,2] [] [] t172291 = true := by
  decide +kernel
def t172290 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t172290_ok : checkTreeNode 12 85 13 [1,6,11,3,0,0,4,5,0,8,2] [12] [] t172290 = true := by
  decide +kernel
def t172289 : CertTree := (.dual 8 [(1,p 0x2239482c418820c2)] [])
theorem t172289_ok : checkTreeNode 12 85 13 [1,10,0,3,0,5,4,12,7,6,2] [] [] t172289 = true := by
  decide +kernel
def t172288 : CertTree := (.conflictDup 3 5 8 11)
theorem t172288_ok : checkTreeNode 12 85 13 [1,10,0,3,12,5,4,0,7,6,2] [] [] t172288 = true := by
  decide +kernel
def t172287 : CertTree := (.conflictDup 2 4 8 11)
theorem t172287_ok : checkTreeNode 12 85 13 [1,10,12,3,0,5,4,0,7,6,2] [] [] t172287 = true := by
  decide +kernel
def t172286 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t172286_ok : checkTreeNode 12 85 13 [1,10,0,3,0,5,4,0,7,6,2] [12] [] t172286 = true := by
  decide +kernel
def t172285 : CertTree := (.dual 9 [(1,p 0x1e39481ca3122082)] [])
theorem t172285_ok : checkTreeNode 12 85 13 [1,0,7,3,0,5,4,12,11,6,2] [] [] t172285 = true := by
  decide +kernel
def t172284 : CertTree := (.conflictDup 4 6 8 10)
theorem t172284_ok : checkTreeNode 12 85 13 [1,0,7,3,12,5,4,0,11,6,2] [] [] t172284 = true := by
  decide +kernel
def t172283 : CertTree := (.conflictDup 1 3 8 11)
theorem t172283_ok : checkTreeNode 12 85 13 [1,12,7,3,0,5,4,0,11,6,2] [] [] t172283 = true := by
  decide +kernel
def t172282 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t172282_ok : checkTreeNode 12 85 13 [1,0,7,3,0,5,4,0,11,6,2] [12] [] t172282 = true := by
  decide +kernel
def t172281 : CertTree := (.branch false t194033 [(4,t194034),(7,t194035),(8,t194036)])
theorem t172281_ok : checkTreeNode 12 85 13 [1,11,7,3,0,5,4,0,0,6,2] [] [] t172281 = true := by
  dsimp only [t172281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194033_ok,t194034_ok,t194035_ok,t194036_ok]
  decide +kernel
def t172280 : CertTree := (.conflictDup 5 8 8 11)
theorem t172280_ok : checkTreeNode 12 85 13 [1,6,0,3,0,5,4,12,11,8,2] [] [] t172280 = true := by
  decide +kernel
def t172279 : CertTree := (.conflictDup 4 7 8 11)
theorem t172279_ok : checkTreeNode 12 85 13 [1,6,0,3,12,5,4,0,11,8,2] [] [] t172279 = true := by
  decide +kernel
def t172278 : CertTree := (.conflictDup 1 4 8 11)
theorem t172278_ok : checkTreeNode 12 85 13 [1,6,12,3,0,5,4,0,11,8,2] [] [] t172278 = true := by
  decide +kernel
def t172277 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t172277_ok : checkTreeNode 12 85 13 [1,6,0,3,0,5,4,0,11,8,2] [12] [] t172277 = true := by
  decide +kernel
def t172276 : CertTree := (.conflictDup 5 8 8 10)
theorem t172276_ok : checkTreeNode 12 85 13 [1,6,0,3,0,5,4,11,12,8,2] [] [] t172276 = true := by
  decide +kernel
def t172275 : CertTree := (.conflictDup 3 5 6 8)
theorem t172275_ok : checkTreeNode 12 85 13 [1,6,0,3,12,5,4,11,0,8,2] [] [] t172275 = true := by
  decide +kernel
def t172274 : CertTree := (.conflictDup 2 4 6 8)
theorem t172274_ok : checkTreeNode 12 85 13 [1,6,12,3,0,5,4,11,0,8,2] [] [] t172274 = true := by
  decide +kernel
def t172273 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t172273_ok : checkTreeNode 12 85 13 [1,6,0,3,0,5,4,11,0,8,2] [12] [] t172273 = true := by
  decide +kernel
def t172272 : CertTree := (.conflictDup 1 4 8 10)
theorem t172272_ok : checkTreeNode 12 85 13 [1,6,11,3,0,5,4,0,12,8,2] [] [] t172272 = true := by
  decide +kernel
def t172271 : CertTree := (.conflictDup 0 4 5 8)
theorem t172271_ok : checkTreeNode 12 85 13 [1,6,11,3,0,5,4,12,0,8,2] [] [] t172271 = true := by
  decide +kernel
def t172270 : CertTree := (.conflictDup 0 4 4 7)
theorem t172270_ok : checkTreeNode 12 85 13 [1,6,11,3,12,5,4,0,0,8,2] [] [] t172270 = true := by
  decide +kernel
def t172269 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t172269_ok : checkTreeNode 12 85 13 [1,6,11,3,0,5,4,0,0,8,2] [12] [] t172269 = true := by
  decide +kernel
def t172268 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2)] [])
theorem t172268_ok : checkTreeNode 12 85 13 [1,10,0,3,5,0,4,12,6,7,2] [] [] t172268 = true := by
  decide +kernel
def t172267 : CertTree := (.advance 8 10 t194032)
theorem t172267_ok : checkTreeNode 12 85 13 [1,10,0,3,5,12,4,0,6,7,2] [] [] t172267 = true := by
  dsimp only [t172267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194032_ok]
  decide +kernel
def t172266 : CertTree := (.conflictDup 2 4 8 11)
theorem t172266_ok : checkTreeNode 12 85 13 [1,10,12,3,5,0,4,0,6,7,2] [] [] t172266 = true := by
  decide +kernel
def t172265 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t172265_ok : checkTreeNode 12 85 13 [1,10,0,3,5,0,4,0,6,7,2] [12] [] t172265 = true := by
  decide +kernel
def t172264 : CertTree := (.dual 9 [(1,p 0x1e39481ca3122082)] [])
theorem t172264_ok : checkTreeNode 12 85 13 [1,0,5,3,0,6,4,12,11,7,2] [] [] t172264 = true := by
  decide +kernel
def t172263 : CertTree := (.conflictDup 2 5 8 11)
theorem t172263_ok : checkTreeNode 12 85 13 [1,0,5,3,12,6,4,0,11,7,2] [] [] t172263 = true := by
  decide +kernel
def t172262 : CertTree := (.conflictDup 1 4 8 11)
theorem t172262_ok : checkTreeNode 12 85 13 [1,12,5,3,0,6,4,0,11,7,2] [] [] t172262 = true := by
  decide +kernel
def t172261 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t172261_ok : checkTreeNode 12 85 13 [1,0,5,3,0,6,4,0,11,7,2] [12] [] t172261 = true := by
  decide +kernel
def t172260 : CertTree := (.conflictDup 5 8 8 11)
theorem t172260_ok : checkTreeNode 12 85 13 [1,0,5,3,0,6,4,11,12,7,2] [] [] t172260 = true := by
  decide +kernel
def t172259 : CertTree := (.conflictDup 3 5 6 8)
theorem t172259_ok : checkTreeNode 12 85 13 [1,0,5,3,12,6,4,11,0,7,2] [] [] t172259 = true := by
  decide +kernel
def t172258 : CertTree := (.conflictDup 0 4 5 8)
theorem t172258_ok : checkTreeNode 12 85 13 [1,12,5,3,0,6,4,11,0,7,2] [] [] t172258 = true := by
  decide +kernel
def t172257 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t172257_ok : checkTreeNode 12 85 13 [1,0,5,3,0,6,4,11,0,7,2] [12] [] t172257 = true := by
  decide +kernel
def t137722 : CertTree := (.dual 9997 [(333,p 0x9a2394834518828c2),(667,p 0x89e31482c418820c2),(333,p 0x89e314824418820c2),(667,p 0x1a294a)] [])
theorem t137722_ok : checkTreeNode 12 85 12 [1,6,0,3,0,0,4,5,11,8,2] [] [] t137722 = true := by
  decide +kernel
def t137721 : CertTree := (.branch false t172294 [(2,t172295),(4,t172296),(8,t172297)])
theorem t137721_ok : checkTreeNode 12 85 12 [1,6,0,3,0,11,4,5,0,8,2] [] [] t137721 = true := by
  dsimp only [t137721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172294_ok,t172295_ok,t172296_ok,t172297_ok]
  decide +kernel
def t137720 : CertTree := (.dual 20 [(1,p 0x5cb4a05a4e4c8314418834518828c2),(1,p 0x5cb4a05a4e4c831439882c518828c2)] [])
theorem t137720_ok : checkTreeNode 12 85 12 [1,6,0,3,11,0,4,5,0,8,2] [] [] t137720 = true := by
  decide +kernel
def t137719 : CertTree := (.branch false t172290 [(4,t172291),(5,t172292),(8,t172293)])
theorem t137719_ok : checkTreeNode 12 85 12 [1,6,11,3,0,0,4,5,0,8,2] [] [] t137719 = true := by
  dsimp only [t137719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172290_ok,t172291_ok,t172292_ok,t172293_ok]
  decide +kernel
def t137718 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t137718_ok : checkTreeNode 12 85 12 [1,6,0,3,0,0,4,5,0,8,2] [11] [] t137718 = true := by
  decide +kernel
def t137717 : CertTree := (.branch false t172286 [(2,t172287),(4,t172288),(7,t172289)])
theorem t137717_ok : checkTreeNode 12 85 12 [1,10,0,3,0,5,4,0,7,6,2] [] [] t137717 = true := by
  dsimp only [t137717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172286_ok,t172287_ok,t172288_ok,t172289_ok]
  decide +kernel
def t137716 : CertTree := (.branch false t172282 [(1,t172283),(4,t172284),(7,t172285)])
theorem t137716_ok : checkTreeNode 12 85 12 [1,0,7,3,0,5,4,0,11,6,2] [] [] t137716 = true := by
  dsimp only [t137716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172282_ok,t172283_ok,t172284_ok,t172285_ok]
  decide +kernel
def t137715 : CertTree := (.dual 13 [(1,p 0x5cb4a05a4e2d262241481ca3162882),(1,p 0x25290a1082)] [])
theorem t137715_ok : checkTreeNode 12 85 12 [1,0,7,3,0,5,4,11,0,6,2] [] [] t137715 = true := by
  decide +kernel
def t137714 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t137714_ok : checkTreeNode 12 85 12 [1,0,7,3,11,5,4,0,0,6,2] [] [] t137714 = true := by
  decide +kernel
def t137713 : CertTree := (.advance 0 2 t172281)
theorem t137713_ok : checkTreeNode 12 85 12 [1,11,7,3,0,5,4,0,0,6,2] [] [] t137713 = true := by
  dsimp only [t137713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172281_ok]
  decide +kernel
def t137712 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t137712_ok : checkTreeNode 12 85 12 [1,0,7,3,0,5,4,0,0,6,2] [11] [] t137712 = true := by
  decide +kernel
def t137711 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t137711_ok : checkTreeNode 12 85 12 [1,7,0,3,0,5,4,11,6,10,2] [] [] t137711 = true := by
  decide +kernel
def t137710 : CertTree := (.conflictDup 4 6 8 10)
theorem t137710_ok : checkTreeNode 12 85 12 [1,7,0,3,11,5,4,0,6,10,2] [] [] t137710 = true := by
  decide +kernel
def t137709 : CertTree := (.conflictDup 1 3 8 11)
theorem t137709_ok : checkTreeNode 12 85 12 [1,7,11,3,0,5,4,0,6,10,2] [] [] t137709 = true := by
  decide +kernel
def t137708 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t137708_ok : checkTreeNode 12 85 12 [1,7,0,3,0,5,4,0,6,10,2] [11] [] t137708 = true := by
  decide +kernel
def t137707 : CertTree := (.branch false t172277 [(2,t172278),(4,t172279),(7,t172280)])
theorem t137707_ok : checkTreeNode 12 85 12 [1,6,0,3,0,5,4,0,11,8,2] [] [] t137707 = true := by
  dsimp only [t137707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172277_ok,t172278_ok,t172279_ok,t172280_ok]
  decide +kernel
def t137706 : CertTree := (.branch false t172273 [(2,t172274),(4,t172275),(8,t172276)])
theorem t137706_ok : checkTreeNode 12 85 12 [1,6,0,3,0,5,4,11,0,8,2] [] [] t137706 = true := by
  dsimp only [t137706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172273_ok,t172274_ok,t172275_ok,t172276_ok]
  decide +kernel
def t137705 : CertTree := (.dual 10004 [(556,p 0x5d72d071683094144a083c718838c2),(277,p 0x174c841c420c24418820c2)] [])
theorem t137705_ok : checkTreeNode 12 85 12 [1,6,0,3,11,5,4,0,0,8,2] [] [] t137705 = true := by
  decide +kernel
def t137704 : CertTree := (.branch false t172269 [(4,t172270),(7,t172271),(8,t172272)])
theorem t137704_ok : checkTreeNode 12 85 12 [1,6,11,3,0,5,4,0,0,8,2] [] [] t137704 = true := by
  dsimp only [t137704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172269_ok,t172270_ok,t172271_ok,t172272_ok]
  decide +kernel
def t137703 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t137703_ok : checkTreeNode 12 85 12 [1,6,0,3,0,5,4,0,0,8,2] [11] [] t137703 = true := by
  decide +kernel
def t137702 : CertTree := (.conflictDup 5 8 8 11)
theorem t137702_ok : checkTreeNode 12 85 12 [1,6,0,3,0,5,4,11,8,10,2] [] [] t137702 = true := by
  decide +kernel
def t137701 : CertTree := (.conflictDup 4 7 8 11)
theorem t137701_ok : checkTreeNode 12 85 12 [1,6,0,3,11,5,4,0,8,10,2] [] [] t137701 = true := by
  decide +kernel
def t137700 : CertTree := (.conflictDup 1 4 8 11)
theorem t137700_ok : checkTreeNode 12 85 12 [1,6,11,3,0,5,4,0,8,10,2] [] [] t137700 = true := by
  decide +kernel
def t137699 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t137699_ok : checkTreeNode 12 85 12 [1,6,0,3,0,5,4,0,8,10,2] [11] [] t137699 = true := by
  decide +kernel
def t137698 : CertTree := (.branch false t172265 [(2,t172266),(5,t172267),(7,t172268)])
theorem t137698_ok : checkTreeNode 12 85 12 [1,10,0,3,5,0,4,0,6,7,2] [] [] t137698 = true := by
  dsimp only [t137698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172265_ok,t172266_ok,t172267_ok,t172268_ok]
  decide +kernel
def t137697 : CertTree := (.branch false t172261 [(1,t172262),(4,t172263),(7,t172264)])
theorem t137697_ok : checkTreeNode 12 85 12 [1,0,5,3,0,6,4,0,11,7,2] [] [] t137697 = true := by
  dsimp only [t137697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172261_ok,t172262_ok,t172263_ok,t172264_ok]
  decide +kernel
def t137696 : CertTree := (.branch false t172257 [(1,t172258),(4,t172259),(8,t172260)])
theorem t137696_ok : checkTreeNode 12 85 12 [1,0,5,3,0,6,4,11,0,7,2] [] [] t137696 = true := by
  dsimp only [t137696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172257_ok,t172258_ok,t172259_ok,t172260_ok]
  decide +kernel
def t137695 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t137695_ok : checkTreeNode 12 85 12 [1,0,5,3,11,6,4,0,0,7,2] [] [] t137695 = true := by
  decide +kernel
def t137694 : CertTree := (.dual 10003 [(1429,p 0x174c841c420c3c62903146),(4285,p 0x264210)] [])
theorem t137694_ok : checkTreeNode 12 85 12 [1,11,5,3,0,6,4,0,0,7,2] [] [] t137694 = true := by
  decide +kernel
def t137693 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t137693_ok : checkTreeNode 12 85 12 [1,0,5,3,0,6,4,0,0,7,2] [11] [] t137693 = true := by
  decide +kernel
def t99171 : CertTree := (.branch false t137718 [(2,t137719),(4,t137720),(5,t137721),(8,t137722)])
theorem t99171_ok : checkTreeNode 12 85 11 [1,6,0,3,0,0,4,5,0,8,2] [] [] t99171 = true := by
  dsimp only [t99171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137718_ok,t137719_ok,t137720_ok,t137721_ok,t137722_ok]
  decide +kernel
def t99170 : CertTree := (.conflictDup 5 7 9 11)
theorem t99170_ok : checkTreeNode 12 85 11 [1,6,0,3,0,8,4,5,0,10,2] [] [] t99170 = true := by
  decide +kernel
def t99169 : CertTree := (.dual 10002 [(153,p 0xb96a48b5205a8e2d462649483c618830c2),(229,p 0xb96a48b5205a8e29462241482c418820c2),(1068,p 0x2e5a922d481e314824418820c2)] [])
theorem t99169_ok : checkTreeNode 12 85 11 [1,6,0,3,0,8,4,5,10,0,2] [] [] t99169 = true := by
  decide +kernel
def t99168 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e2c518828c2),(417,p 0x175cb4a0524e24418820c2),(1250,p 0x5294)] [])
theorem t99168_ok : checkTreeNode 12 85 11 [1,6,0,3,10,8,4,5,0,0,2] [] [] t99168 = true := by
  decide +kernel
def t99167 : CertTree := (.conflictDup 0 3 5 8)
theorem t99167_ok : checkTreeNode 12 85 11 [1,6,10,3,0,8,4,5,0,0,2] [] [] t99167 = true := by
  decide +kernel
def t99166 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t99166_ok : checkTreeNode 12 85 11 [1,6,0,3,0,8,4,5,0,0,2] [10] [] t99166 = true := by
  decide +kernel
def t99165 : CertTree := (.dual 48 [(2,p 0x4472906962882),(1,p 0x3c62905922082),(2,p 0x3c62904922082),(3,p 0x34529038e1882),(1,p 0x14a50a1082)] [])
theorem t99165_ok : checkTreeNode 12 85 11 [1,0,0,3,0,5,4,10,7,6,2] [] [] t99165 = true := by
  decide +kernel
def t99164 : CertTree := (.conflictDup 4 6 8 11)
theorem t99164_ok : checkTreeNode 12 85 11 [1,0,0,3,10,5,4,0,7,6,2] [] [] t99164 = true := by
  decide +kernel
def t99163 : CertTree := (.conflictDup 2 4 8 10)
theorem t99163_ok : checkTreeNode 12 85 11 [1,0,10,3,0,5,4,0,7,6,2] [] [] t99163 = true := by
  decide +kernel
def t99162 : CertTree := (.advance 0 2 t137717)
theorem t99162_ok : checkTreeNode 12 85 11 [1,10,0,3,0,5,4,0,7,6,2] [] [] t99162 = true := by
  dsimp only [t99162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137717_ok]
  decide +kernel
def t99161 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c4472906962882),(1,p 0x5c941c420c3c62905922082),(2,p 0x5c841c420c3c62904922082),(3,p 0x22420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t99161_ok : checkTreeNode 12 85 11 [1,0,0,3,0,5,4,0,7,6,2] [10] [] t99161 = true := by
  decide +kernel
def t99160 : CertTree := (.branch false t137712 [(1,t137713),(4,t137714),(7,t137715),(8,t137716)])
theorem t99160_ok : checkTreeNode 12 85 11 [1,0,7,3,0,5,4,0,0,6,2] [] [] t99160 = true := by
  dsimp only [t99160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137712_ok,t137713_ok,t137714_ok,t137715_ok,t137716_ok]
  decide +kernel
def t99159 : CertTree := (.branch false t137708 [(2,t137709),(4,t137710),(7,t137711)])
theorem t99159_ok : checkTreeNode 12 85 11 [1,7,0,3,0,5,4,0,6,10,2] [] [] t99159 = true := by
  dsimp only [t99159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137708_ok,t137709_ok,t137710_ok,t137711_ok]
  decide +kernel
def t99158 : CertTree := (.dual 10002 [(153,p 0xb96a48b5205a8e2d462649483c618830c2),(229,p 0xb96a48b5205a8e29462241482c418820c2),(1068,p 0x2e5a922d481e314824418820c2)] [])
theorem t99158_ok : checkTreeNode 12 85 11 [1,7,0,3,0,5,4,10,6,0,2] [] [] t99158 = true := by
  decide +kernel
def t99157 : CertTree := (.dual 34 [(2,p 0xb96a4972d071683094144a083c718838c2),(1,p 0x5cb5244a1024318818c2)] [])
theorem t99157_ok : checkTreeNode 12 85 11 [1,7,0,3,10,5,4,0,6,0,2] [] [] t99157 = true := by
  decide +kernel
def t99156 : CertTree := (.dual 10001 [(667,p 0x2e5a924c941c420c3c72902946),(1333,p 0x172d49264a0e21061a3148)] [])
theorem t99156_ok : checkTreeNode 12 85 11 [1,7,10,3,0,5,4,0,6,0,2] [] [] t99156 = true := by
  decide +kernel
def t99155 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t99155_ok : checkTreeNode 12 85 11 [1,7,0,3,0,5,4,0,6,0,2] [10] [] t99155 = true := by
  decide +kernel
def t99154 : CertTree := (.branch false t137703 [(2,t137704),(4,t137705),(7,t137706),(8,t137707)])
theorem t99154_ok : checkTreeNode 12 85 11 [1,6,0,3,0,5,4,0,0,8,2] [] [] t99154 = true := by
  dsimp only [t99154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137703_ok,t137704_ok,t137705_ok,t137706_ok,t137707_ok]
  decide +kernel
def t99153 : CertTree := (.branch false t137699 [(2,t137700),(4,t137701),(7,t137702)])
theorem t99153_ok : checkTreeNode 12 85 11 [1,6,0,3,0,5,4,0,8,10,2] [] [] t99153 = true := by
  dsimp only [t99153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137699_ok,t137700_ok,t137701_ok,t137702_ok]
  decide +kernel
def t99152 : CertTree := (.dual 10002 [(153,p 0xb96a48b5205a8e2d462649483c618830c2),(229,p 0xb96a48b5205a8e29462241482c418820c2),(1068,p 0x2e5a922d481e314824418820c2)] [])
theorem t99152_ok : checkTreeNode 12 85 11 [1,6,0,3,0,5,4,10,8,0,2] [] [] t99152 = true := by
  decide +kernel
def t99151 : CertTree := (.dual 34 [(2,p 0xb96a4972d071683094144a083c718838c2),(1,p 0x5cb5244a1024318818c2)] [])
theorem t99151_ok : checkTreeNode 12 85 11 [1,6,0,3,10,5,4,0,8,0,2] [] [] t99151 = true := by
  decide +kernel
def t99150 : CertTree := (.dual 10001 [(667,p 0x2e5a924c941c420c3c72902946),(1333,p 0x172d49264a0e21061a3148)] [])
theorem t99150_ok : checkTreeNode 12 85 11 [1,6,10,3,0,5,4,0,8,0,2] [] [] t99150 = true := by
  decide +kernel
def t99149 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t99149_ok : checkTreeNode 12 85 11 [1,6,0,3,0,5,4,0,8,0,2] [10] [] t99149 = true := by
  decide +kernel
def t99148 : CertTree := (.conflictDup 6 8 9 11)
theorem t99148_ok : checkTreeNode 12 85 11 [1,6,0,3,0,5,4,8,0,10,2] [] [] t99148 = true := by
  decide +kernel
def t99147 : CertTree := (.dual 10002 [(153,p 0xb96a48b5205a8e2d462649483c618830c2),(229,p 0xb96a48b5205a8e29462241482c418820c2),(1068,p 0x2e5a922d481e314824418820c2)] [])
theorem t99147_ok : checkTreeNode 12 85 11 [1,6,0,3,0,5,4,8,10,0,2] [] [] t99147 = true := by
  decide +kernel
def t99146 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c34518828c2),(1,p 0x175cb4a04a4e2c418820c2),(2,p 0xbae5a5024418820c2),(3,p 0x2e5a521c318818c2),(1,p 0x5a94)] [])
theorem t99146_ok : checkTreeNode 12 85 11 [1,6,0,3,10,5,4,8,0,0,2] [] [] t99146 = true := by
  decide +kernel
def t99145 : CertTree := (.conflictDup 0 3 5 8)
theorem t99145_ok : checkTreeNode 12 85 11 [1,6,10,3,0,5,4,8,0,0,2] [] [] t99145 = true := by
  decide +kernel
def t99144 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t99144_ok : checkTreeNode 12 85 11 [1,6,0,3,0,5,4,8,0,0,2] [10] [] t99144 = true := by
  decide +kernel
def t99143 : CertTree := (.dual 10003 [(357,p 0x99062863105922082),(1072,p 0x88e62863105922082),(357,p 0xd18c50a1082),(357,p 0xa1082)] [])
theorem t99143_ok : checkTreeNode 12 85 11 [1,0,0,3,5,0,4,10,6,7,2] [] [] t99143 = true := by
  decide +kernel
def t99142 : CertTree := (.conflictDup 4 6 8 11)
theorem t99142_ok : checkTreeNode 12 85 11 [1,0,0,3,5,10,4,0,6,7,2] [] [] t99142 = true := by
  decide +kernel
def t99141 : CertTree := (.conflictDup 2 4 8 10)
theorem t99141_ok : checkTreeNode 12 85 11 [1,0,10,3,5,0,4,0,6,7,2] [] [] t99141 = true := by
  decide +kernel
def t99140 : CertTree := (.advance 0 2 t137698)
theorem t99140_ok : checkTreeNode 12 85 11 [1,10,0,3,5,0,4,0,6,7,2] [] [] t99140 = true := by
  dsimp only [t99140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137698_ok]
  decide +kernel
def t99139 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873106962882),(1,p 0x5c941c88e62863105922082),(2,p 0x5c841c88e62863104922082),(3,p 0x22420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t99139_ok : checkTreeNode 12 85 11 [1,0,0,3,5,0,4,0,6,7,2] [10] [] t99139 = true := by
  decide +kernel
def t99138 : CertTree := (.branch false t137693 [(1,t137694),(4,t137695),(7,t137696),(8,t137697)])
theorem t99138_ok : checkTreeNode 12 85 11 [1,0,5,3,0,6,4,0,0,7,2] [] [] t99138 = true := by
  dsimp only [t99138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137693_ok,t137694_ok,t137695_ok,t137696_ok,t137697_ok]
  decide +kernel
def t61221 : CertTree := (.advance 9 11 t99171)
theorem t61221_ok : checkTreeNode 12 85 10 [1,6,0,3,0,0,4,5,0,8,2] [] [] t61221 = true := by
  dsimp only [t61221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99171_ok]
  decide +kernel
def t61220 : CertTree := (.branch false t99166 [(2,t99167),(4,t99168),(8,t99169),(9,t99170)])
theorem t61220_ok : checkTreeNode 12 85 10 [1,6,0,3,0,8,4,5,0,0,2] [] [] t61220 = true := by
  dsimp only [t61220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99166_ok,t99167_ok,t99168_ok,t99169_ok,t99170_ok]
  decide +kernel
def t61219 : CertTree := (.branch false t99161 [(1,t99162),(2,t99163),(4,t99164),(7,t99165)])
theorem t61219_ok : checkTreeNode 12 85 10 [1,0,0,3,0,5,4,0,7,6,2] [] [] t61219 = true := by
  dsimp only [t61219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99161_ok,t99162_ok,t99163_ok,t99164_ok,t99165_ok]
  decide +kernel
def t61218 : CertTree := (.advance 2 4 t99160)
theorem t61218_ok : checkTreeNode 12 85 10 [1,0,7,3,0,5,4,0,0,6,2] [] [] t61218 = true := by
  dsimp only [t61218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99160_ok]
  decide +kernel
def t61217 : CertTree := (.branch false t99155 [(2,t99156),(4,t99157),(7,t99158),(9,t99159)])
theorem t61217_ok : checkTreeNode 12 85 10 [1,7,0,3,0,5,4,0,6,0,2] [] [] t61217 = true := by
  dsimp only [t61217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99155_ok,t99156_ok,t99157_ok,t99158_ok,t99159_ok]
  decide +kernel
def t61216 : CertTree := (.advance 9 11 t99154)
theorem t61216_ok : checkTreeNode 12 85 10 [1,6,0,3,0,5,4,0,0,8,2] [] [] t61216 = true := by
  dsimp only [t61216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99154_ok]
  decide +kernel
def t61215 : CertTree := (.branch false t99149 [(2,t99150),(4,t99151),(7,t99152),(9,t99153)])
theorem t61215_ok : checkTreeNode 12 85 10 [1,6,0,3,0,5,4,0,8,0,2] [] [] t61215 = true := by
  dsimp only [t61215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99149_ok,t99150_ok,t99151_ok,t99152_ok,t99153_ok]
  decide +kernel
def t61214 : CertTree := (.branch false t99144 [(2,t99145),(4,t99146),(8,t99147),(9,t99148)])
theorem t61214_ok : checkTreeNode 12 85 10 [1,6,0,3,0,5,4,8,0,0,2] [] [] t61214 = true := by
  dsimp only [t61214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99144_ok,t99145_ok,t99146_ok,t99147_ok,t99148_ok]
  decide +kernel
def t61213 : CertTree := (.branch false t99139 [(1,t99140),(2,t99141),(5,t99142),(7,t99143)])
theorem t61213_ok : checkTreeNode 12 85 10 [1,0,0,3,5,0,4,0,6,7,2] [] [] t61213 = true := by
  dsimp only [t61213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99139_ok,t99140_ok,t99141_ok,t99142_ok,t99143_ok]
  decide +kernel
def t61212 : CertTree := (.advance 5 7 t99138)
theorem t61212_ok : checkTreeNode 12 85 10 [1,0,5,3,0,6,4,0,0,7,2] [] [] t61212 = true := by
  dsimp only [t61212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t99138_ok]
  decide +kernel
def t32486 : CertTree := (.advance 6 8 t61221)
theorem t32486_ok : checkTreeNode 12 85 9 [1,6,0,3,0,0,4,5,0,8,2] [] [] t32486 = true := by
  dsimp only [t32486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61221_ok]
  decide +kernel
def t32485 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t32485_ok : checkTreeNode 12 85 9 [1,6,0,3,0,0,4,5,8,0,2] [] [] t32485 = true := by
  decide +kernel
def t32484 : CertTree := (.advance 6 8 t61220)
theorem t32484_ok : checkTreeNode 12 85 9 [1,6,0,3,0,8,4,5,0,0,2] [] [] t32484 = true := by
  dsimp only [t32484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61220_ok]
  decide +kernel
def t32483 : CertTree := (.dual 9 [(1,p 0x175cb4a05a4e44831441882c518828c2)] [])
theorem t32483_ok : checkTreeNode 12 85 9 [1,6,0,3,8,0,4,5,0,0,2] [] [] t32483 = true := by
  decide +kernel
def t32482 : CertTree := (.dual 10001 [(526,p 0x175cb4a05a4e4d11ca40c51852882942),(527,p 0x5d72d281293913c62902946),(526,p 0x174c94a08962948)] [])
theorem t32482_ok : checkTreeNode 12 85 9 [1,6,8,3,0,0,4,5,0,0,2] [] [] t32482 = true := by
  decide +kernel
def t32481 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t32481_ok : checkTreeNode 12 85 9 [1,6,0,3,0,0,4,5,0,0,2] [8] [] t32481 = true := by
  decide +kernel
def t32480 : CertTree := (.advance 5 7 t61219)
theorem t32480_ok : checkTreeNode 12 85 9 [1,0,0,3,0,5,4,0,7,6,2] [] [] t32480 = true := by
  dsimp only [t32480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61219_ok]
  decide +kernel
def t32479 : CertTree := (.advance 5 7 t61218)
theorem t32479_ok : checkTreeNode 12 85 9 [1,0,7,3,0,5,4,0,0,6,2] [] [] t32479 = true := by
  dsimp only [t32479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61218_ok]
  decide +kernel
def t32478 : CertTree := (.advance 5 7 t61217)
theorem t32478_ok : checkTreeNode 12 85 9 [1,7,0,3,0,5,4,0,6,0,2] [] [] t32478 = true := by
  dsimp only [t32478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61217_ok]
  decide +kernel
def t32477 : CertTree := (.advance 5 7 t61216)
theorem t32477_ok : checkTreeNode 12 85 9 [1,6,0,3,0,5,4,0,0,8,2] [] [] t32477 = true := by
  dsimp only [t32477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61216_ok]
  decide +kernel
def t32476 : CertTree := (.advance 5 7 t61215)
theorem t32476_ok : checkTreeNode 12 85 9 [1,6,0,3,0,5,4,0,8,0,2] [] [] t32476 = true := by
  dsimp only [t32476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61215_ok]
  decide +kernel
def t32475 : CertTree := (.advance 5 7 t61214)
theorem t32475_ok : checkTreeNode 12 85 9 [1,6,0,3,0,5,4,8,0,0,2] [] [] t32475 = true := by
  dsimp only [t32475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61214_ok]
  decide +kernel
def t32474 : CertTree := (.dual 9998 [(769,p 0x175d72d0712830841442083c618830c2),(769,p 0xba64210),(1154,p 0x2e4a52)] [])
theorem t32474_ok : checkTreeNode 12 85 9 [1,6,0,3,8,5,4,0,0,0,2] [] [] t32474 = true := by
  decide +kernel
def t32473 : CertTree := (.dual 10001 [(1429,p 0x2eba64a0e21061e3148),(714,p 0x175d121071a2948),(714,p 0x5d344841c294a)] [])
theorem t32473_ok : checkTreeNode 12 85 9 [1,6,8,3,0,5,4,0,0,0,2] [] [] t32473 = true := by
  decide +kernel
def t32472 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t32472_ok : checkTreeNode 12 85 9 [1,6,0,3,0,5,4,0,0,0,2] [8] [] t32472 = true := by
  decide +kernel
def t32471 : CertTree := (.advance 9 11 t61213)
theorem t32471_ok : checkTreeNode 12 85 9 [1,0,0,3,5,0,4,0,6,7,2] [] [] t32471 = true := by
  dsimp only [t32471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61213_ok]
  decide +kernel
def t32470 : CertTree := (.advance 9 11 t61212)
theorem t32470_ok : checkTreeNode 12 85 9 [1,0,5,3,0,6,4,0,0,7,2] [] [] t32470 = true := by
  dsimp only [t32470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t61212_ok]
  decide +kernel
def t16283 : CertTree := (.dual 48 [(2,p 0x134472906962882),(1,p 0x113c62905922082),(2,p 0x113c62904922082),(3,p 0xf34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t16283_ok : checkTreeNode 12 85 8 [1,0,0,3,0,0,4,5,7,6,2] [] [] t16283 = true := by
  decide +kernel
def t16282 : CertTree := (.dual 9998 [(333,p 0xb96940b49c5a4c44829079a3082),(500,p 0xb96940b49c5a4c4482906922082),(834,p 0x48a1082),(1000,p 0xa1082)] [])
theorem t16282_ok : checkTreeNode 12 85 8 [1,0,0,3,0,7,4,5,0,6,2] [] [] t16282 = true := by
  decide +kernel
def t16281 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t16281_ok : checkTreeNode 12 85 8 [1,0,0,3,7,0,4,5,0,6,2] [] [] t16281 = true := by
  decide +kernel
def t16280 : CertTree := (.dual 10001 [(781,p 0xb96940b49c9a2394818a3162882),(313,p 0xb96940949c89a294814a3122082),(156,p 0xd14a50a1082),(781,p 0x18c60a1082)] [])
theorem t16280_ok : checkTreeNode 12 85 8 [1,0,7,3,0,0,4,5,0,6,2] [] [] t16280 = true := by
  decide +kernel
def t16279 : CertTree := (.conflictDup 0 2 9 11)
theorem t16279_ok : checkTreeNode 12 85 8 [1,7,0,3,0,0,4,5,0,6,2] [] [] t16279 = true := by
  decide +kernel
def t16278 : CertTree := (.dual 48 [(2,p 0x172d281693934472906962882),(1,p 0x172d281293913c62905922082),(2,p 0xb9694113c62904922082),(3,p 0x16948f34529038e1882),(1,p 0xd14a50a1082)] [])
theorem t16278_ok : checkTreeNode 12 85 8 [1,0,0,3,0,0,4,5,0,6,2] [7] [] t16278 = true := by
  decide +kernel
def t16277 : CertTree := (.branch false t32481 [(2,t32482),(4,t32483),(5,t32484),(8,t32485),(9,t32486)])
theorem t16277_ok : checkTreeNode 12 85 8 [1,6,0,3,0,0,4,5,0,0,2] [] [] t16277 = true := by
  dsimp only [t16277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32481_ok,t32482_ok,t32483_ok,t32484_ok,t32485_ok,t32486_ok]
  decide +kernel
def t16276 : CertTree := (.advance 9 11 t32480)
theorem t16276_ok : checkTreeNode 12 85 8 [1,0,0,3,0,5,4,0,7,6,2] [] [] t16276 = true := by
  dsimp only [t16276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32480_ok]
  decide +kernel
def t16275 : CertTree := (.dual 9998 [(333,p 0xb96940b49c5a4c44829079a3082),(500,p 0xb96940b49c5a4c4482906922082),(834,p 0x48a1082),(1000,p 0xa1082)] [])
theorem t16275_ok : checkTreeNode 12 85 8 [1,0,0,3,0,5,4,7,0,6,2] [] [] t16275 = true := by
  decide +kernel
def t16274 : CertTree := (.dual 10000 [(51,p 0xbae5a0e2d0616828a41089e3882),(306,p 0xbae5a0e2d0616828841089e3882),(51,p 0xbae5a0e2d0616828841079a3082),(1208,p 0x1744841c38e1882),(51,p 0x1721080a1082),(136,p 0x21080a1082)] [])
theorem t16274_ok : checkTreeNode 12 85 8 [1,0,0,3,7,5,4,0,0,6,2] [] [] t16274 = true := by
  decide +kernel
def t16273 : CertTree := (.advance 9 11 t32479)
theorem t16273_ok : checkTreeNode 12 85 8 [1,0,7,3,0,5,4,0,0,6,2] [] [] t16273 = true := by
  dsimp only [t16273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32479_ok]
  decide +kernel
def t16272 : CertTree := (.conflictDup 0 2 9 11)
theorem t16272_ok : checkTreeNode 12 85 8 [1,7,0,3,0,5,4,0,0,6,2] [] [] t16272 = true := by
  decide +kernel
def t16271 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c4472906962882),(1,p 0x175c941c420c3c62905922082),(2,p 0x175c841c420c3c62904922082),(3,p 0xba2420e34529038e1882),(1,p 0x421014a50a1082)] [])
theorem t16271_ok : checkTreeNode 12 85 8 [1,0,0,3,0,5,4,0,0,6,2] [7] [] t16271 = true := by
  decide +kernel
def t16270 : CertTree := (.conflictDup 5 7 9 11)
theorem t16270_ok : checkTreeNode 12 85 8 [1,0,0,3,0,5,4,0,6,7,2] [] [] t16270 = true := by
  decide +kernel
def t16269 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4472906962882),(1,p 0x5cb5245a903c62905922082),(2,p 0x5cb5245a903c62904922082),(3,p 0x2e5a9234529038e1882),(1,p 0x5a9414a50a1082)] [])
theorem t16269_ok : checkTreeNode 12 85 8 [1,0,0,3,0,5,4,7,6,0,2] [] [] t16269 = true := by
  decide +kernel
def t16268 : CertTree := (.dual 9998 [(294,p 0x172d492e5a0e290614828841079a3082),(294,p 0xb96a497290712830941469a3082),(294,p 0x2e5a924c841c38e1882),(294,p 0xb96a48942038e1882),(883,p 0x16a50842038a1082),(882,p 0x5294)] [])
theorem t16268_ok : checkTreeNode 12 85 8 [1,0,0,3,7,5,4,0,6,0,2] [] [] t16268 = true := by
  decide +kernel
def t16267 : CertTree := (.dual 8 [(1,p 0x172d492e4a0e25061e394818a3122082),(1,p 0x2d4a0a1082)] [])
theorem t16267_ok : checkTreeNode 12 85 8 [1,0,7,3,0,5,4,0,6,0,2] [] [] t16267 = true := by
  decide +kernel
def t16266 : CertTree := (.advance 0 2 t32478)
theorem t16266_ok : checkTreeNode 12 85 8 [1,7,0,3,0,5,4,0,6,0,2] [] [] t16266 = true := by
  dsimp only [t16266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32478_ok]
  decide +kernel
def t16265 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c4472906962882),(1,p 0x2e5a925c941c420c3c62905922082),(2,p 0x2e5a925c841c420c3c62904922082),(3,p 0x172d4922420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t16265_ok : checkTreeNode 12 85 8 [1,0,0,3,0,5,4,0,6,0,2] [7] [] t16265 = true := by
  decide +kernel
def t16264 : CertTree := (.branch false t32472 [(2,t32473),(4,t32474),(7,t32475),(8,t32476),(9,t32477)])
theorem t16264_ok : checkTreeNode 12 85 8 [1,6,0,3,0,5,4,0,0,0,2] [] [] t16264 = true := by
  dsimp only [t16264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32472_ok,t32473_ok,t32474_ok,t32475_ok,t32476_ok,t32477_ok]
  decide +kernel
def t16263 : CertTree := (.advance 3 5 t32471)
theorem t16263_ok : checkTreeNode 12 85 8 [1,0,0,3,5,0,4,0,6,7,2] [] [] t16263 = true := by
  dsimp only [t16263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32471_ok]
  decide +kernel
def t16262 : CertTree := (.dual 10002 [(531,p 0x172d4916a40b51c99062873106962882),(439,p 0xb96a48b52088e62873106962882),(151,p 0xb96a48a52068c628631048a1082),(19,p 0x172d491a318a18c40a1082),(34,p 0x1729491a318a18c40a1082),(351,p 0x2e529218c60a1082),(215,p 0x5a9418c60a1082),(351,p 0x2d4a0a1082)] [])
theorem t16262_ok : checkTreeNode 12 85 8 [1,0,0,3,5,0,4,7,6,0,2] [] [] t16262 = true := by
  decide +kernel
def t16261 : CertTree := (.dual 9998 [(294,p 0x172d492e5a0e290614828841079a3082),(294,p 0xb96a497290712830941469a3082),(294,p 0x2e5a924c841c38e1882),(294,p 0xb96a48942038e1882),(883,p 0x16a50842038a1082),(882,p 0x5294)] [])
theorem t16261_ok : checkTreeNode 12 85 8 [1,0,0,3,5,7,4,0,6,0,2] [] [] t16261 = true := by
  decide +kernel
def t16260 : CertTree := (.dual 10001 [(455,p 0x172d492e5a0e4c8314398818c3162882),(454,p 0xb96a497250722398a18c4122082),(909,p 0x5cb524890838f18c50e1882)] [])
theorem t16260_ok : checkTreeNode 12 85 8 [1,0,7,3,5,0,4,0,6,0,2] [] [] t16260 = true := by
  decide +kernel
def t16259 : CertTree := (.conflictDup 0 2 3 5)
theorem t16259_ok : checkTreeNode 12 85 8 [1,7,0,3,5,0,4,0,6,0,2] [] [] t16259 = true := by
  decide +kernel
def t16258 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873106962882),(1,p 0x2e5a925c941c88e62863105922082),(2,p 0x2e5a925c841c88e62863104922082),(3,p 0x172d4922420e3c631438e1882),(1,p 0xb528421018c60a1082)] [])
theorem t16258_ok : checkTreeNode 12 85 8 [1,0,0,3,5,0,4,0,6,0,2] [7] [] t16258 = true := by
  decide +kernel
def t16257 : CertTree := (.advance 2 4 t32470)
theorem t16257_ok : checkTreeNode 12 85 8 [1,0,5,3,0,6,4,0,0,7,2] [] [] t16257 = true := by
  dsimp only [t16257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t32470_ok]
  decide +kernel
def t16256 : CertTree := (.dual 8 [(1,p 0x172d492e4a0e25061e394818a3122082),(1,p 0x2d4a0a1082)] [])
theorem t16256_ok : checkTreeNode 12 85 8 [1,0,5,3,0,6,4,0,7,0,2] [] [] t16256 = true := by
  decide +kernel
def t16255 : CertTree := (.dual 10002 [(179,p 0x175cb4a05a4e2d2622414820a31a3082),(892,p 0x175cb4a04a4e25261e394818a3122082),(715,p 0x1725290e1882)] [])
theorem t16255_ok : checkTreeNode 12 85 8 [1,0,5,3,0,6,4,7,0,0,2] [] [] t16255 = true := by
  decide +kernel
def t16254 : CertTree := (.conflictDup 3 5 5 7)
theorem t16254_ok : checkTreeNode 12 85 8 [1,0,5,3,7,6,4,0,0,0,2] [] [] t16254 = true := by
  decide +kernel
def t16253 : CertTree := (.conflictDup 0 2 2 4)
theorem t16253_ok : checkTreeNode 12 85 8 [1,7,5,3,0,6,4,0,0,0,2] [] [] t16253 = true := by
  decide +kernel
def t16252 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394818a3162882),(1,p 0x2ebae4a0e21061e314814a3122082),(2,p 0x175d7210710830f18a4122082),(3,p 0xbae890838d14a40e1882),(1,p 0xb528421014a50a1082)] [])
theorem t16252_ok : checkTreeNode 12 85 8 [1,0,5,3,0,6,4,0,0,0,2] [7] [] t16252 = true := by
  decide +kernel
def t7525 : CertTree := (.branch false t16278 [(1,t16279),(2,t16280),(4,t16281),(5,t16282),(8,t16283)])
theorem t7525_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,4,5,0,6,2] [] [] t7525 = true := by
  dsimp only [t7525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16278_ok,t16279_ok,t16280_ok,t16281_ok,t16282_ok,t16283_ok]
  decide +kernel
def t7524 : CertTree := (.dual 10001 [(625,p 0x2e5a922d4816a3934472906962882),(156,p 0x2e5a922d4816a3913c62904922082),(313,p 0x172d4916a4113c62904922082),(156,p 0x172d4916a4112c52904922082),(469,p 0x16a50d14a50a1082)] [])
theorem t7524_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,4,5,6,0,2] [] [] t7524 = true := by
  decide +kernel
def t7523 : CertTree := (.dual 9998 [(833,p 0x2eb96940b49c5a4c4482906962882),(834,p 0xb52848a1082)] [])
theorem t7523_ok : checkTreeNode 12 85 7 [1,0,0,3,0,6,4,5,0,0,2] [] [] t7523 = true := by
  decide +kernel
def t7522 : CertTree := (.conflictDup 3 5 6 8)
theorem t7522_ok : checkTreeNode 12 85 7 [1,0,0,3,6,0,4,5,0,0,2] [] [] t7522 = true := by
  decide +kernel
def t7521 : CertTree := (.conflictDup 2 4 6 8)
theorem t7521_ok : checkTreeNode 12 85 7 [1,0,6,3,0,0,4,5,0,0,2] [] [] t7521 = true := by
  decide +kernel
def t7520 : CertTree := (.advance 0 2 t16277)
theorem t7520_ok : checkTreeNode 12 85 7 [1,6,0,3,0,0,4,5,0,0,2] [] [] t7520 = true := by
  dsimp only [t7520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16277_ok]
  decide +kernel
def t7519 : CertTree := (.dual 48 [(2,p 0x5d72d281693934472906962882),(1,p 0x5d72d281293913c62905922082),(2,p 0x2eb9694113c62904922082),(3,p 0xb96948f34529038e1882),(1,p 0x16a50d14a50a1082)] [])
theorem t7519_ok : checkTreeNode 12 85 7 [1,0,0,3,0,0,4,5,0,0,2] [6] [] t7519 = true := by
  decide +kernel
def t7518 : CertTree := (.branch false t16271 [(1,t16272),(2,t16273),(4,t16274),(7,t16275),(8,t16276)])
theorem t7518_ok : checkTreeNode 12 85 7 [1,0,0,3,0,5,4,0,0,6,2] [] [] t7518 = true := by
  dsimp only [t7518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16271_ok,t16272_ok,t16273_ok,t16274_ok,t16275_ok,t16276_ok]
  decide +kernel
def t7517 : CertTree := (.branch false t16265 [(1,t16266),(2,t16267),(4,t16268),(7,t16269),(9,t16270)])
theorem t7517_ok : checkTreeNode 12 85 7 [1,0,0,3,0,5,4,0,6,0,2] [] [] t7517 = true := by
  dsimp only [t7517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16265_ok,t16266_ok,t16267_ok,t16268_ok,t16269_ok,t16270_ok]
  decide +kernel
def t7516 : CertTree := (.dual 9998 [(833,p 0x2eb96940b49c5a4c4482906962882),(834,p 0xb52848a1082)] [])
theorem t7516_ok : checkTreeNode 12 85 7 [1,0,0,3,0,5,4,6,0,0,2] [] [] t7516 = true := by
  decide +kernel
def t7515 : CertTree := (.conflictDup 3 5 5 7)
theorem t7515_ok : checkTreeNode 12 85 7 [1,0,0,3,6,5,4,0,0,0,2] [] [] t7515 = true := by
  decide +kernel
def t7514 : CertTree := (.conflictDup 2 4 5 7)
theorem t7514_ok : checkTreeNode 12 85 7 [1,0,6,3,0,5,4,0,0,0,2] [] [] t7514 = true := by
  decide +kernel
def t7513 : CertTree := (.advance 0 2 t16264)
theorem t7513_ok : checkTreeNode 12 85 7 [1,6,0,3,0,5,4,0,0,0,2] [] [] t7513 = true := by
  dsimp only [t7513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16264_ok]
  decide +kernel
def t7512 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c4472906962882),(1,p 0x5d75c941c420c3c62905922082),(2,p 0x5d75c841c420c3c62904922082),(3,p 0x2eba2420e34529038e1882),(1,p 0xb528421014a50a1082)] [])
theorem t7512_ok : checkTreeNode 12 85 7 [1,0,0,3,0,5,4,0,0,0,2] [6] [] t7512 = true := by
  decide +kernel
def t7511 : CertTree := (.conflictDup 3 5 9 11)
theorem t7511_ok : checkTreeNode 12 85 7 [1,0,0,3,5,0,4,0,0,6,2] [] [] t7511 = true := by
  decide +kernel
def t7510 : CertTree := (.branch false t16258 [(1,t16259),(2,t16260),(5,t16261),(7,t16262),(9,t16263)])
theorem t7510_ok : checkTreeNode 12 85 7 [1,0,0,3,5,0,4,0,6,0,2] [] [] t7510 = true := by
  dsimp only [t7510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16258_ok,t16259_ok,t16260_ok,t16261_ok,t16262_ok,t16263_ok]
  decide +kernel
def t7509 : CertTree := (.dual 10 [(1,p 0x2eb96940b49c99062873106962882)] [])
theorem t7509_ok : checkTreeNode 12 85 7 [1,0,0,3,5,0,4,6,0,0,2] [] [] t7509 = true := by
  decide +kernel
def t7508 : CertTree := (.dual 9998 [(294,p 0x2ebae5a0e290614828841079a3082),(294,p 0x175d7290712830941469a3082),(294,p 0x5d74c841c38e1882),(294,p 0x175c942038e1882),(883,p 0x174c842038a1082),(882,p 0x5294)] [])
theorem t7508_ok : checkTreeNode 12 85 7 [1,0,0,3,5,6,4,0,0,0,2] [] [] t7508 = true := by
  decide +kernel
def t7507 : CertTree := (.dual 10002 [(531,p 0x2ebae5a0e4c8314398818c3162882),(439,p 0x2ebae4a0e447314398818c3162882),(151,p 0x5d729081a318a18c40a1082),(19,p 0x5d725081a318a18c40a1082),(15,p 0x5d525081a318a18c40a1082),(19,p 0x5d521081a318a18c40a1082),(351,p 0xbaa421018c60a1082),(195,p 0xb528421018c60a1082),(20,p 0x5a9418c60a1082),(351,p 0x2d4a0a1082)] [])
theorem t7507_ok : checkTreeNode 12 85 7 [1,0,6,3,5,0,4,0,0,0,2] [] [] t7507 = true := by
  decide +kernel
def t7506 : CertTree := (.dual 10004 [(488,p 0x2ebae5a0e4c831441883c518828c2),(244,p 0x2ebae5a0e448314418834518828c2),(244,p 0x2ebaa4a0e44731439882c518828c2),(1463,p 0x2e4a52)] [])
theorem t7506_ok : checkTreeNode 12 85 7 [1,6,0,3,5,0,4,0,0,0,2] [] [] t7506 = true := by
  decide +kernel
def t7505 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873106962882),(1,p 0x5d75c941c88e62863105922082),(2,p 0x5d75c841c88e62863104922082),(3,p 0x2eba2420e3c631438e1882),(1,p 0xb528421018c60a1082)] [])
theorem t7505_ok : checkTreeNode 12 85 7 [1,0,0,3,5,0,4,0,0,0,2] [6] [] t7505 = true := by
  decide +kernel
def t7504 : CertTree := (.conflictDup 2 4 9 11)
theorem t7504_ok : checkTreeNode 12 85 7 [1,0,5,3,0,0,4,0,0,6,2] [] [] t7504 = true := by
  decide +kernel
def t7503 : CertTree := (.dual 10000 [(655,p 0x2e5a925cb41c99e39481ca3162882),(178,p 0x2e5a925cb41c99e394818a3122082),(298,p 0x172d49264a0e3cd14a4122082),(476,p 0x172d4910840f14a50e1882)] [])
theorem t7503_ok : checkTreeNode 12 85 7 [1,0,5,3,0,0,4,0,6,0,2] [] [] t7503 = true := by
  decide +kernel
def t7502 : CertTree := (.dual 10002 [(114,p 0x2eb96940b49cba2414820a31a3082),(454,p 0x2eb96940b49c9a2394818a3162882),(796,p 0x2eb92940949c89a294814a3122082),(113,p 0x2e4a5220c60e1882)] [])
theorem t7502_ok : checkTreeNode 12 85 7 [1,0,5,3,0,0,4,6,0,0,2] [] [] t7502 = true := by
  decide +kernel
def t7501 : CertTree := (.branch false t16252 [(1,t16253),(4,t16254),(7,t16255),(8,t16256),(9,t16257)])
theorem t7501_ok : checkTreeNode 12 85 7 [1,0,5,3,0,6,4,0,0,0,2] [] [] t7501 = true := by
  dsimp only [t7501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16252_ok,t16253_ok,t16254_ok,t16255_ok,t16256_ok,t16257_ok]
  decide +kernel
def t7500 : CertTree := (.dual 10002 [(531,p 0x2ebae5a0e4c8314398818c3162882),(439,p 0x2ebae4a0e447314398818c3162882),(151,p 0x5d729081a318a18c40a1082),(19,p 0x5d725081a318a18c40a1082),(15,p 0x5d525081a318a18c40a1082),(19,p 0x5d521081a318a18c40a1082),(351,p 0xbaa421018c60a1082),(195,p 0xb528421018c60a1082),(20,p 0x5a9418c60a1082),(351,p 0x2d4a0a1082)] [])
theorem t7500_ok : checkTreeNode 12 85 7 [1,0,5,3,6,0,4,0,0,0,2] [] [] t7500 = true := by
  decide +kernel
def t7499 : CertTree := (.dual 10002 [(55,p 0x2ebae5a0e4d11ca40c51862883142),(164,p 0x2ebae5a0e4d11ca40c51852882942),(54,p 0x2ebae4a0e45118a40c51852882942),(765,p 0xbaeb9283913c62902946),(55,p 0xbaea9083913c62902946),(492,p 0x5d744841c79a2948),(328,p 0x5d321081e294a),(218,p 0x5a9421081a294a)] [])
theorem t7499_ok : checkTreeNode 12 85 7 [1,6,5,3,0,0,4,0,0,0,2] [] [] t7499 = true := by
  decide +kernel
def t7498 : CertTree := (.dual 48 [(2,p 0x5d75cb41c9a2394818a3162882),(1,p 0x5d75c941c89e314814a3122082),(2,p 0x2ebae420e44f18a4122082),(3,p 0x2eba2420e3cd14a40e1882),(1,p 0x2d4a10840d14a50a1082)] [])
theorem t7498_ok : checkTreeNode 12 85 7 [1,0,5,3,0,0,4,0,0,0,2] [6] [] t7498 = true := by
  decide +kernel
def t2926 : CertTree := (.branch false t7519 [(1,t7520),(2,t7521),(4,t7522),(5,t7523),(8,t7524),(9,t7525)])
theorem t2926_ok : checkTreeNode 12 85 6 [1,0,0,3,0,0,4,5,0,0,2] [] [] t2926 = true := by
  dsimp only [t2926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7519_ok,t7520_ok,t7521_ok,t7522_ok,t7523_ok,t7524_ok,t7525_ok]
  decide +kernel
def t2925 : CertTree := (.branch false t7512 [(1,t7513),(2,t7514),(4,t7515),(7,t7516),(8,t7517),(9,t7518)])
theorem t2925_ok : checkTreeNode 12 85 6 [1,0,0,3,0,5,4,0,0,0,2] [] [] t2925 = true := by
  dsimp only [t2925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7512_ok,t7513_ok,t7514_ok,t7515_ok,t7516_ok,t7517_ok,t7518_ok]
  decide +kernel
def t2924 : CertTree := (.branch false t7505 [(1,t7506),(2,t7507),(5,t7508),(7,t7509),(8,t7510),(9,t7511)])
theorem t2924_ok : checkTreeNode 12 85 6 [1,0,0,3,5,0,4,0,0,0,2] [] [] t2924 = true := by
  dsimp only [t2924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7505_ok,t7506_ok,t7507_ok,t7508_ok,t7509_ok,t7510_ok,t7511_ok]
  decide +kernel
def t2923 : CertTree := (.branch false t7498 [(1,t7499),(4,t7500),(5,t7501),(7,t7502),(8,t7503),(9,t7504)])
theorem t2923_ok : checkTreeNode 12 85 6 [1,0,5,3,0,0,4,0,0,0,2] [] [] t2923 = true := by
  dsimp only [t2923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7498_ok,t7499_ok,t7500_ok,t7501_ok,t7502_ok,t7503_ok,t7504_ok]
  decide +kernel
end Pure12L85
