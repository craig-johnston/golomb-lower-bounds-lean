import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t187868 : CertTree := (.conflictDup 5 7 8 11)
theorem t187868_ok : checkTreeNode 12 85 14 [1,6,11,0,2,8,13,3,12,4,5] [] [] t187868 = true := by
  decide +kernel
def t187867 : CertTree := (.conflictDup 2 4 7 11)
theorem t187867_ok : checkTreeNode 12 85 14 [1,6,11,13,2,8,0,3,12,4,5] [] [] t187867 = true := by
  decide +kernel
def t187866 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t187866_ok : checkTreeNode 12 85 14 [1,6,11,0,2,8,0,3,12,4,5] [13] [] t187866 = true := by
  decide +kernel
def t160548 : CertTree := (.conflictDup 3 6 8 11)
theorem t160548_ok : checkTreeNode 12 85 13 [1,6,0,11,2,8,0,3,12,4,5] [] [] t160548 = true := by
  decide +kernel
def t160547 : CertTree := (.dual 10 [(1,p 0x5cb4a0524e34518828c2),(2,p 0x4a52)] [])
theorem t160547_ok : checkTreeNode 12 85 13 [1,6,0,11,2,8,12,3,0,4,5] [] [] t160547 = true := by
  decide +kernel
def t160546 : CertTree := (.dual 10 [(1,p 0x5cb4a0a90730839439c8),(1,p 0x94a439ce),(1,p 0x4a52)] [])
theorem t160546_ok : checkTreeNode 12 85 13 [1,6,12,11,2,8,0,3,0,4,5] [] [] t160546 = true := by
  decide +kernel
def t160545 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t160545_ok : checkTreeNode 12 85 13 [1,6,0,11,2,8,0,3,0,4,5] [12] [] t160545 = true := by
  decide +kernel
def t160544 : CertTree := (.branch false t187866 [(3,t187867),(6,t187868)])
theorem t160544_ok : checkTreeNode 12 85 13 [1,6,11,0,2,8,0,3,12,4,5] [] [] t160544 = true := by
  dsimp only [t160544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187866_ok,t187867_ok,t187868_ok]
  decide +kernel
def t160543 : CertTree := (.dual 33 [(2,p 0x2e5a502d2714930a49488c41862083102),(1,p 0x2e5a5025271a2906)] [])
theorem t160543_ok : checkTreeNode 12 85 13 [1,6,11,0,2,8,12,3,0,4,5] [] [] t160543 = true := by
  decide +kernel
def t160542 : CertTree := (.dual 10003 [(455,p 0x2e5a5054839841ca),(909,p 0x2e5a504c839841ca)] [])
theorem t160542_ok : checkTreeNode 12 85 13 [1,6,11,12,2,8,0,3,0,4,5] [] [] t160542 = true := by
  decide +kernel
def t160541 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t160541_ok : checkTreeNode 12 85 13 [1,6,11,0,2,8,0,3,0,4,5] [12] [] t160541 = true := by
  decide +kernel
def t122227 : CertTree := (.dual 11 [(1,p 0x1320e610728d2c318818c2),(2,p 0x10738d1c318818c2)] [])
theorem t122227_ok : checkTreeNode 12 85 12 [1,6,0,0,2,8,0,3,11,4,5] [] [] t122227 = true := by
  decide +kernel
def t122226 : CertTree := (.dual 5000 [(345,p 0x5cb4a05a4e252612929134518828c2),(172,p 0x172d2812938d2c318818c2),(690,p 0x18c6)] [])
theorem t122226_ok : checkTreeNode 12 85 12 [1,6,0,0,2,8,11,3,0,4,5] [] [] t122226 = true := by
  decide +kernel
def t122225 : CertTree := (.branch false t160545 [(2,t160546),(6,t160547),(8,t160548)])
theorem t122225_ok : checkTreeNode 12 85 12 [1,6,0,11,2,8,0,3,0,4,5] [] [] t122225 = true := by
  dsimp only [t122225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160545_ok,t160546_ok,t160547_ok,t160548_ok]
  decide +kernel
def t122224 : CertTree := (.branch false t160541 [(3,t160542),(6,t160543),(8,t160544)])
theorem t122224_ok : checkTreeNode 12 85 12 [1,6,11,0,2,8,0,3,0,4,5] [] [] t122224 = true := by
  dsimp only [t122224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t160541_ok,t160542_ok,t160543_ok,t160544_ok]
  decide +kernel
def t122223 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t122223_ok : checkTreeNode 12 85 12 [1,6,0,0,2,8,0,3,0,4,5] [11] [] t122223 = true := by
  decide +kernel
def t122222 : CertTree := (.conflictDup 0 3 8 10)
theorem t122222_ok : checkTreeNode 12 85 12 [1,6,8,0,2,10,0,3,11,4,5] [] [] t122222 = true := by
  decide +kernel
def t122221 : CertTree := (.conflictDup 1 3 6 8)
theorem t122221_ok : checkTreeNode 12 85 12 [1,6,8,0,2,10,11,3,0,4,5] [] [] t122221 = true := by
  decide +kernel
def t122220 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t122220_ok : checkTreeNode 12 85 12 [1,6,8,11,2,10,0,3,0,4,5] [] [] t122220 = true := by
  decide +kernel
def t122219 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t122219_ok : checkTreeNode 12 85 12 [1,6,8,0,2,10,0,3,0,4,5] [11] [] t122219 = true := by
  decide +kernel
def t85272 : CertTree := (.branch false t122223 [(2,t122224),(3,t122225),(6,t122226),(8,t122227)])
theorem t85272_ok : checkTreeNode 12 85 11 [1,6,0,0,2,8,0,3,0,4,5] [] [] t85272 = true := by
  dsimp only [t85272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122223_ok,t122224_ok,t122225_ok,t122226_ok,t122227_ok]
  decide +kernel
def t85271 : CertTree := (.conflictDup 1 3 8 10)
theorem t85271_ok : checkTreeNode 12 85 11 [1,6,8,0,2,0,0,3,10,4,5] [] [] t85271 = true := by
  decide +kernel
def t85270 : CertTree := (.dual 5000 [(484,p 0x5cb4a0524e44831468a41852082902),(161,p 0x172d2812939120c5162906)] [])
theorem t85270_ok : checkTreeNode 12 85 11 [1,6,8,0,2,0,10,3,0,4,5] [] [] t85270 = true := by
  decide +kernel
def t85269 : CertTree := (.branch false t122219 [(3,t122220),(6,t122221),(8,t122222)])
theorem t85269_ok : checkTreeNode 12 85 11 [1,6,8,0,2,10,0,3,0,4,5] [] [] t85269 = true := by
  dsimp only [t85269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t122219_ok,t122220_ok,t122221_ok,t122222_ok]
  decide +kernel
def t85268 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t85268_ok : checkTreeNode 12 85 11 [1,6,8,10,2,0,0,3,0,4,5] [] [] t85268 = true := by
  decide +kernel
def t85267 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t85267_ok : checkTreeNode 12 85 11 [1,6,8,0,2,0,0,3,0,4,5] [10] [] t85267 = true := by
  decide +kernel
def t49351 : CertTree := (.advance 4 6 t85272)
theorem t49351_ok : checkTreeNode 12 85 10 [1,6,0,0,2,8,0,3,0,4,5] [] [] t49351 = true := by
  dsimp only [t49351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85272_ok]
  decide +kernel
def t49350 : CertTree := (.branch false t85267 [(3,t85268),(5,t85269),(6,t85270),(8,t85271)])
theorem t49350_ok : checkTreeNode 12 85 10 [1,6,8,0,2,0,0,3,0,4,5] [] [] t49350 = true := by
  dsimp only [t49350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t85267_ok,t85268_ok,t85269_ok,t85270_ok,t85271_ok]
  decide +kernel
def t25467 : CertTree := (.dual 10002 [(417,p 0x2e990628f2c518828c2),(416,p 0x2278c628b1c318818c2),(1667,p 0x2268c628b1c318818c2),(833,p 0xf3463142908)] [])
theorem t25467_ok : checkTreeNode 12 85 9 [1,6,0,0,2,0,0,3,8,4,5] [] [] t25467 = true := by
  decide +kernel
def t25466 : CertTree := (.dual 10003 [(762,p 0xb96940b49c990628f34518828c2),(95,p 0xb96940b49c890628d2c518828c2),(191,p 0xb96940a49c890628b2c318818c2),(571,p 0x631818c6)] [])
theorem t25466_ok : checkTreeNode 12 85 9 [1,6,0,0,2,0,8,3,0,4,5] [] [] t25466 = true := by
  decide +kernel
def t25465 : CertTree := (.advance 9 11 t49351)
theorem t25465_ok : checkTreeNode 12 85 9 [1,6,0,0,2,8,0,3,0,4,5] [] [] t25465 = true := by
  dsimp only [t25465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49351_ok]
  decide +kernel
def t25464 : CertTree := (.dual 9 [(1,p 0xb96941544831439882c518828c2),(1,p 0x94a4318c)] [])
theorem t25464_ok : checkTreeNode 12 85 9 [1,6,0,8,2,0,0,3,0,4,5] [] [] t25464 = true := by
  decide +kernel
def t25463 : CertTree := (.advance 9 11 t49350)
theorem t25463_ok : checkTreeNode 12 85 9 [1,6,8,0,2,0,0,3,0,4,5] [] [] t25463 = true := by
  dsimp only [t25463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t49350_ok]
  decide +kernel
def t25462 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t25462_ok : checkTreeNode 12 85 9 [1,6,0,0,2,0,0,3,0,4,5] [8] [] t25462 = true := by
  decide +kernel
def t12476 : CertTree := (.branch false t25462 [(2,t25463),(3,t25464),(5,t25465),(6,t25466),(8,t25467)])
theorem t12476_ok : checkTreeNode 12 85 8 [1,6,0,0,2,0,0,3,0,4,5] [] [] t12476 = true := by
  dsimp only [t12476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t25462_ok,t25463_ok,t25464_ok,t25465_ok,t25466_ok,t25467_ok]
  decide +kernel
def t5320 : CertTree := (.conflictDup 7 9 9 11)
theorem t5320_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,0,3,6,4,5] [] [] t5320 = true := by
  decide +kernel
def t5319 : CertTree := (.conflictDup 6 8 9 11)
theorem t5319_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,6,3,0,4,5] [] [] t5319 = true := by
  decide +kernel
def t5318 : CertTree := (.dual 25 [(1,p 0x172d282641cc20e51a6962882),(3,p 0x172d282241cc20e51a58e1882)] [])
theorem t5318_ok : checkTreeNode 12 85 7 [1,0,0,0,2,6,0,3,0,4,5] [] [] t5318 = true := by
  decide +kernel
def t5317 : CertTree := (.dual 10 [(1,p 0x172d282e89062873106962882),(1,p 0x4a5218c60a1082)] [])
theorem t5317_ok : checkTreeNode 12 85 7 [1,0,0,6,2,0,0,3,0,4,5] [] [] t5317 = true := by
  decide +kernel
def t5316 : CertTree := (.dual 10001 [(789,p 0x172d282a890628d1883162882),(527,p 0x172d2826890628b14830e1882),(526,p 0x18c60a1082)] [])
theorem t5316_ok : checkTreeNode 12 85 7 [1,0,6,0,2,0,0,3,0,4,5] [] [] t5316 = true := by
  decide +kernel
def t5315 : CertTree := (.advance 0 2 t12476)
theorem t5315_ok : checkTreeNode 12 85 7 [1,6,0,0,2,0,0,3,0,4,5] [] [] t5315 = true := by
  dsimp only [t5315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12476_ok]
  decide +kernel
def t5314 : CertTree := (.dual 48 [(2,p 0x2e5a505d320c51e6962882),(1,p 0x2e5a504d11cc51a5922082),(2,p 0x2e5a504511cc51a4922082),(3,p 0x5a5244f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t5314_ok : checkTreeNode 12 85 7 [1,0,0,0,2,0,0,3,0,4,5] [6] [] t5314 = true := by
  decide +kernel
def t1897 : CertTree := (.branch false t5314 [(1,t5315),(2,t5316),(3,t5317),(5,t5318),(6,t5319),(8,t5320)])
theorem t1897_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,0,3,0,4,5] [] [] t1897 = true := by
  dsimp only [t1897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5314_ok,t5315_ok,t5316_ok,t5317_ok,t5318_ok,t5319_ok,t5320_ok]
  decide +kernel
def t1896 : CertTree := (.dual 48 [(2,p 0xb96b50b5a45ad05d320c51e6962882),(1,p 0xb96b50b5a45ad04d11cc51a5922082),(2,p 0xb96b50b5a45ad04511cc51a4922082),(3,p 0x5cb5a85ad244f18c51638e1882),(1,p 0x172d6a1e318c10840a1082),(15,p 0x5ad6)] [])
theorem t1896_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,0,3,5,4,0] [] [] t1896 = true := by
  decide +kernel
def t1895 : CertTree := (.dual 9999 [(165,p 0xb96b5172d2816939520c5226962882),(331,p 0xb96b5172d2816939120c51e5962882),(578,p 0xb96b5172d2816939120c51a5922082),(83,p 0x2e5ad41cc61238e1082),(579,p 0x2e5ad418c61238a1082),(578,p 0xb96b50631838a1082)] [])
theorem t1895_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,5,3,0,4,0] [] [] t1895 = true := by
  decide +kernel
def t1894 : CertTree := (.dual 8 [(1,p 0xb96b5172d282649cc20e51a6922082),(2,p 0xb5ac1084)] [])
theorem t1894_ok : checkTreeNode 12 85 6 [1,0,0,0,2,5,0,3,0,4,0] [] [] t1894 = true := by
  decide +kernel
def t1893 : CertTree := (.dual 9998 [(588,p 0xb96b5172d282e99062883106962882),(588,p 0xb96b5172d282688c62863105922082),(589,p 0x2e5ad418c60a1082),(294,p 0x2d6b0a1082)] [])
theorem t1893_ok : checkTreeNode 12 85 6 [1,0,0,5,2,0,0,3,0,4,0] [] [] t1893 = true := by
  decide +kernel
def t1892 : CertTree := (.dual 20 [(2,p 0xb96b5172d282e990628d1883162882),(1,p 0xb96b50d18c50e1882),(2,p 0x5ad6)] [])
theorem t1892_ok : checkTreeNode 12 85 6 [1,0,5,0,2,0,0,3,0,4,0] [] [] t1892 = true := by
  decide +kernel
def t1891 : CertTree := (.dual 9 [(1,p 0xb96b5172d282a990628d2c518828c2),(1,p 0xb5ac318c),(1,p 0x5ad6)] [])
theorem t1891_ok : checkTreeNode 12 85 6 [1,5,0,0,2,0,0,3,0,4,0] [] [] t1891 = true := by
  decide +kernel
def t1890 : CertTree := (.dual 48 [(2,p 0x172d6a2e5a505d320c51e6962882),(1,p 0x172d6a2e5a504d11cc51a5922082),(2,p 0x172d6a2e5a504511cc51a4922082),(3,p 0x5cb5a85a5244f18c51638e1882),(1,p 0x172d6a1e318c10840a1082),(15,p 0x5ad6)] [])
theorem t1890_ok : checkTreeNode 12 85 6 [1,0,0,0,2,0,0,3,0,4,0] [5] [] t1890 = true := by
  decide +kernel
def t525 : CertTree := (.branch false t1890 [(1,t1891),(2,t1892),(3,t1893),(5,t1894),(6,t1895),(8,t1896),(10,t1897)])
theorem t525_ok : checkTreeNode 12 85 5 [1,0,0,0,2,0,0,3,0,4,0] [] [] t525 = true := by
  dsimp only [t525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1890_ok,t1891_ok,t1892_ok,t1893_ok,t1894_ok,t1895_ok,t1896_ok,t1897_ok]
  decide +kernel
end Pure12L85
