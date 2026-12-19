import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t157734 : CertTree := (.dual 9 [(1,p 0x44831468a41852082902),(2,p 0x318c)] [])
theorem t157734_ok : checkTreeNode 12 85 13 [1,2,8,0,4,0,5,12,9,7,6] [] [] t157734 = true := by
  decide +kernel
def t157733 : CertTree := (.conflictDup 4 6 8 10)
theorem t157733_ok : checkTreeNode 12 85 13 [1,2,8,0,4,12,5,0,9,7,6] [] [] t157733 = true := by
  decide +kernel
def t157732 : CertTree := (.conflictDup 1 4 8 11)
theorem t157732_ok : checkTreeNode 12 85 13 [1,2,8,12,4,0,5,0,9,7,6] [] [] t157732 = true := by
  decide +kernel
def t157731 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t157731_ok : checkTreeNode 12 85 13 [1,2,8,0,4,0,5,0,9,7,6] [12] [] t157731 = true := by
  decide +kernel
def t117763 : CertTree := (.branch false t157731 [(3,t157732),(5,t157733),(7,t157734)])
theorem t117763_ok : checkTreeNode 12 85 12 [1,2,8,0,4,0,5,0,9,7,6] [] [] t117763 = true := by
  dsimp only [t117763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157731_ok,t157732_ok,t157733_ok,t157734_ok]
  decide +kernel
def t117762 : CertTree := (.conflictDup 6 8 8 11)
theorem t117762_ok : checkTreeNode 12 85 12 [1,2,0,0,4,5,11,10,8,7,6] [] [] t117762 = true := by
  decide +kernel
def t117761 : CertTree := (.conflictDup 3 5 8 10)
theorem t117761_ok : checkTreeNode 12 85 12 [1,2,0,11,4,5,0,10,8,7,6] [] [] t117761 = true := by
  decide +kernel
def t117760 : CertTree := (.conflictDup 1 3 9 11)
theorem t117760_ok : checkTreeNode 12 85 12 [1,2,11,0,4,5,0,10,8,7,6] [] [] t117760 = true := by
  decide +kernel
def t117759 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t117759_ok : checkTreeNode 12 85 12 [1,2,0,0,4,5,0,10,8,7,6] [11] [] t117759 = true := by
  decide +kernel
def t117758 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t117758_ok : checkTreeNode 12 85 12 [1,2,0,0,4,5,11,8,10,7,6] [] [] t117758 = true := by
  decide +kernel
def t117757 : CertTree := (.dual 9996 [(333,p 0xb96730939441c834618830c2),(500,p 0x992730839441c834618830c2)] [])
theorem t117757_ok : checkTreeNode 12 85 12 [1,2,0,11,4,5,0,8,10,7,6] [] [] t117757 = true := by
  decide +kernel
def t117756 : CertTree := (.conflictDup 1 3 9 11)
theorem t117756_ok : checkTreeNode 12 85 12 [1,2,11,0,4,5,0,8,10,7,6] [] [] t117756 = true := by
  decide +kernel
def t117755 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t117755_ok : checkTreeNode 12 85 12 [1,2,0,0,4,5,0,8,10,7,6] [11] [] t117755 = true := by
  decide +kernel
def t79268 : CertTree := (.conflictDup 4 7 8 11)
theorem t79268_ok : checkTreeNode 12 85 11 [1,2,0,0,4,8,10,5,9,7,6] [] [] t79268 = true := by
  decide +kernel
def t79267 : CertTree := (.conflictDup 3 6 8 11)
theorem t79267_ok : checkTreeNode 12 85 11 [1,2,0,10,4,8,0,5,9,7,6] [] [] t79267 = true := by
  decide +kernel
def t79266 : CertTree := (.conflictDup 0 3 9 11)
theorem t79266_ok : checkTreeNode 12 85 11 [1,2,10,0,4,8,0,5,9,7,6] [] [] t79266 = true := by
  decide +kernel
def t79265 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t79265_ok : checkTreeNode 12 85 11 [1,2,0,0,4,8,0,5,9,7,6] [10] [] t79265 = true := by
  decide +kernel
def t79264 : CertTree := (.conflictDup 6 8 8 10)
theorem t79264_ok : checkTreeNode 12 85 11 [1,2,9,0,4,0,5,10,8,7,6] [] [] t79264 = true := by
  decide +kernel
def t79263 : CertTree := (.conflictDup 5 7 8 10)
theorem t79263_ok : checkTreeNode 12 85 11 [1,2,9,0,4,10,5,0,8,7,6] [] [] t79263 = true := by
  decide +kernel
def t79262 : CertTree := (.conflictDup 1 4 8 11)
theorem t79262_ok : checkTreeNode 12 85 11 [1,2,9,10,4,0,5,0,8,7,6] [] [] t79262 = true := by
  decide +kernel
def t79261 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t79261_ok : checkTreeNode 12 85 11 [1,2,9,0,4,0,5,0,8,7,6] [10] [] t79261 = true := by
  decide +kernel
def t79260 : CertTree := (.advance 0 3 t117763)
theorem t79260_ok : checkTreeNode 12 85 11 [1,2,8,0,4,0,5,0,9,7,6] [] [] t79260 = true := by
  dsimp only [t79260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117763_ok]
  decide +kernel
def t79259 : CertTree := (.conflictDup 6 8 8 10)
theorem t79259_ok : checkTreeNode 12 85 11 [1,2,9,0,4,0,5,10,7,8,6] [] [] t79259 = true := by
  decide +kernel
def t79258 : CertTree := (.conflictDup 4 6 9 11)
theorem t79258_ok : checkTreeNode 12 85 11 [1,2,9,0,4,10,5,0,7,8,6] [] [] t79258 = true := by
  decide +kernel
def t79257 : CertTree := (.conflictDup 3 5 9 11)
theorem t79257_ok : checkTreeNode 12 85 11 [1,2,9,10,4,0,5,0,7,8,6] [] [] t79257 = true := by
  decide +kernel
def t79256 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t79256_ok : checkTreeNode 12 85 11 [1,2,9,0,4,0,5,0,7,8,6] [10] [] t79256 = true := by
  decide +kernel
def t79255 : CertTree := (.branch false t117759 [(2,t117760),(3,t117761),(6,t117762)])
theorem t79255_ok : checkTreeNode 12 85 11 [1,2,0,0,4,5,0,10,8,7,6] [] [] t79255 = true := by
  dsimp only [t79255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117759_ok,t117760_ok,t117761_ok,t117762_ok]
  decide +kernel
def t79254 : CertTree := (.conflictDup 5 7 8 10)
theorem t79254_ok : checkTreeNode 12 85 11 [1,2,0,0,4,5,10,0,8,7,6] [] [] t79254 = true := by
  decide +kernel
def t79253 : CertTree := (.dual 10000 [(556,p 0x2eb94730939441c834618830c2),(277,p 0x2e990730839439c834618830c2)] [])
theorem t79253_ok : checkTreeNode 12 85 11 [1,2,0,10,4,5,0,0,8,7,6] [] [] t79253 = true := by
  decide +kernel
def t79252 : CertTree := (.conflictDup 0 3 9 11)
theorem t79252_ok : checkTreeNode 12 85 11 [1,2,10,0,4,5,0,0,8,7,6] [] [] t79252 = true := by
  decide +kernel
def t79251 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t79251_ok : checkTreeNode 12 85 11 [1,2,0,0,4,5,0,0,8,7,6] [10] [] t79251 = true := by
  decide +kernel
def t79250 : CertTree := (.branch false t117755 [(2,t117756),(3,t117757),(6,t117758)])
theorem t79250_ok : checkTreeNode 12 85 11 [1,2,0,0,4,5,0,8,10,7,6] [] [] t79250 = true := by
  dsimp only [t79250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117755_ok,t117756_ok,t117757_ok,t117758_ok]
  decide +kernel
def t79249 : CertTree := (.dual 9996 [(370,p 0x5cb4a05a4e252612929134618830c2),(1111,p 0xb92940d1c318818c2),(741,p 0x14948b1c318818c2)] [])
theorem t79249_ok : checkTreeNode 12 85 11 [1,2,0,0,4,5,10,8,0,7,6] [] [] t79249 = true := by
  decide +kernel
def t79248 : CertTree := (.dual 9997 [(833,p 0x5cb4a0992730939441c834618830c2),(2500,p 0x4a52)] [])
theorem t79248_ok : checkTreeNode 12 85 11 [1,2,0,10,4,5,0,8,0,7,6] [] [] t79248 = true := by
  decide +kernel
def t79247 : CertTree := (.conflictDup 0 3 9 11)
theorem t79247_ok : checkTreeNode 12 85 11 [1,2,10,0,4,5,0,8,0,7,6] [] [] t79247 = true := by
  decide +kernel
def t79246 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t79246_ok : checkTreeNode 12 85 11 [1,2,0,0,4,5,0,8,0,7,6] [10] [] t79246 = true := by
  decide +kernel
def t43305 : CertTree := (.branch false t79265 [(2,t79266),(3,t79267),(6,t79268)])
theorem t43305_ok : checkTreeNode 12 85 10 [1,2,0,0,4,8,0,5,9,7,6] [] [] t43305 = true := by
  dsimp only [t43305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79265_ok,t79266_ok,t79267_ok,t79268_ok]
  decide +kernel
def t43304 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e292612929134618830c2),(1111,p 0xa92940b1c318818c2)] [])
theorem t43304_ok : checkTreeNode 12 85 10 [1,2,0,0,4,8,9,5,0,7,6] [] [] t43304 = true := by
  decide +kernel
def t43303 : CertTree := (.conflictDup 3 5 9 11)
theorem t43303_ok : checkTreeNode 12 85 10 [1,2,0,9,4,8,0,5,0,7,6] [] [] t43303 = true := by
  decide +kernel
def t43302 : CertTree := (.conflictDup 0 3 4 6)
theorem t43302_ok : checkTreeNode 12 85 10 [1,2,9,0,4,8,0,5,0,7,6] [] [] t43302 = true := by
  decide +kernel
def t43301 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t43301_ok : checkTreeNode 12 85 10 [1,2,0,0,4,8,0,5,0,7,6] [9] [] t43301 = true := by
  decide +kernel
def t43300 : CertTree := (.dual 5001 [(104,p 0xa92628f2c518828c2),(417,p 0x990628d2c518828c2),(104,p 0x88e628b1c318818c2)] [])
theorem t43300_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,5,9,8,7,6] [] [] t43300 = true := by
  decide +kernel
def t43299 : CertTree := (.conflictDup 4 6 9 11)
theorem t43299_ok : checkTreeNode 12 85 10 [1,2,0,0,4,9,5,0,8,7,6] [] [] t43299 = true := by
  decide +kernel
def t43298 : CertTree := (.conflictDup 3 5 9 11)
theorem t43298_ok : checkTreeNode 12 85 10 [1,2,0,9,4,0,5,0,8,7,6] [] [] t43298 = true := by
  decide +kernel
def t43297 : CertTree := (.branch false t79261 [(3,t79262),(5,t79263),(7,t79264)])
theorem t43297_ok : checkTreeNode 12 85 10 [1,2,9,0,4,0,5,0,8,7,6] [] [] t43297 = true := by
  dsimp only [t43297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79261_ok,t79262_ok,t79263_ok,t79264_ok]
  decide +kernel
def t43296 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t43296_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,5,0,8,7,6] [9] [] t43296 = true := by
  decide +kernel
def t43295 : CertTree := (.advance 1 3 t79260)
theorem t43295_ok : checkTreeNode 12 85 10 [1,2,8,0,4,0,5,0,9,7,6] [] [] t43295 = true := by
  dsimp only [t43295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79260_ok]
  decide +kernel
def t43294 : CertTree := (.dual 10003 [(1053,p 0x5cb4a0524e44831468a41852082902),(526,p 0x4a523c63142108),(1053,p 0x94a4318c)] [])
theorem t43294_ok : checkTreeNode 12 85 10 [1,2,8,0,4,0,5,9,0,7,6] [] [] t43294 = true := by
  decide +kernel
def t43293 : CertTree := (.conflictDup 4 6 9 11)
theorem t43293_ok : checkTreeNode 12 85 10 [1,2,8,0,4,9,5,0,0,7,6] [] [] t43293 = true := by
  decide +kernel
def t43292 : CertTree := (.conflictDup 3 5 9 11)
theorem t43292_ok : checkTreeNode 12 85 10 [1,2,8,9,4,0,5,0,0,7,6] [] [] t43292 = true := by
  decide +kernel
def t43291 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t43291_ok : checkTreeNode 12 85 10 [1,2,8,0,4,0,5,0,0,7,6] [9] [] t43291 = true := by
  decide +kernel
def t43290 : CertTree := (.conflictDup 6 8 9 11)
theorem t43290_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,5,9,7,8,6] [] [] t43290 = true := by
  decide +kernel
def t43289 : CertTree := (.conflictDup 5 7 9 11)
theorem t43289_ok : checkTreeNode 12 85 10 [1,2,0,0,4,9,5,0,7,8,6] [] [] t43289 = true := by
  decide +kernel
def t43288 : CertTree := (.dual 20 [(1,p 0x2e5a0e4c9314398834618828c2),(1,p 0x2e4a0e44831439882c518828c2)] [])
theorem t43288_ok : checkTreeNode 12 85 10 [1,2,0,9,4,0,5,0,7,8,6] [] [] t43288 = true := by
  decide +kernel
def t43287 : CertTree := (.branch false t79256 [(3,t79257),(5,t79258),(7,t79259)])
theorem t43287_ok : checkTreeNode 12 85 10 [1,2,9,0,4,0,5,0,7,8,6] [] [] t43287 = true := by
  dsimp only [t43287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79256_ok,t79257_ok,t79258_ok,t79259_ok]
  decide +kernel
def t43286 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t43286_ok : checkTreeNode 12 85 10 [1,2,0,0,4,0,5,0,7,8,6] [9] [] t43286 = true := by
  decide +kernel
def t43285 : CertTree := (.branch false t79251 [(2,t79252),(3,t79253),(6,t79254),(7,t79255)])
theorem t43285_ok : checkTreeNode 12 85 10 [1,2,0,0,4,5,0,0,8,7,6] [] [] t43285 = true := by
  dsimp only [t43285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79251_ok,t79252_ok,t79253_ok,t79254_ok,t79255_ok]
  decide +kernel
def t43284 : CertTree := (.branch false t79246 [(2,t79247),(3,t79248),(6,t79249),(8,t79250)])
theorem t43284_ok : checkTreeNode 12 85 10 [1,2,0,0,4,5,0,8,0,7,6] [] [] t43284 = true := by
  dsimp only [t43284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79246_ok,t79247_ok,t79248_ok,t79249_ok,t79250_ok]
  decide +kernel
def t21782 : CertTree := (.conflictDup 7 9 9 11)
theorem t21782_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,0,5,8,7,6] [] [] t21782 = true := by
  decide +kernel
def t21781 : CertTree := (.conflictDup 6 8 9 11)
theorem t21781_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,8,5,0,7,6] [] [] t21781 = true := by
  decide +kernel
def t21780 : CertTree := (.branch false t43301 [(2,t43302),(3,t43303),(6,t43304),(8,t43305)])
theorem t21780_ok : checkTreeNode 12 85 9 [1,2,0,0,4,8,0,5,0,7,6] [] [] t21780 = true := by
  dsimp only [t21780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43301_ok,t43302_ok,t43303_ok,t43304_ok,t43305_ok]
  decide +kernel
def t21779 : CertTree := (.dual 10003 [(323,p 0xb9694174c9314418834618830c2),(322,p 0xb9694174c8314398834518828c2),(323,p 0xb96941344831431882c518828c2)] [])
theorem t21779_ok : checkTreeNode 12 85 9 [1,2,0,8,4,0,0,5,0,7,6] [] [] t21779 = true := by
  decide +kernel
def t21778 : CertTree := (.dual 10000 [(1111,p 0xb96941344831468a41852082902),(222,p 0x5494a089e398a),(445,p 0x5494a079a318a),(222,p 0x94a479a318a)] [])
theorem t21778_ok : checkTreeNode 12 85 9 [1,2,8,0,4,0,0,5,0,7,6] [] [] t21778 = true := by
  decide +kernel
def t21777 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t21777_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,0,5,0,7,6] [8] [] t21777 = true := by
  decide +kernel
def t21776 : CertTree := (.branch false t43296 [(2,t43297),(3,t43298),(5,t43299),(7,t43300)])
theorem t21776_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,5,0,8,7,6] [] [] t21776 = true := by
  dsimp only [t21776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43296_ok,t43297_ok,t43298_ok,t43299_ok,t43300_ok]
  decide +kernel
def t21775 : CertTree := (.conflictDup 6 8 9 11)
theorem t21775_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,5,8,0,7,6] [] [] t21775 = true := by
  decide +kernel
def t21774 : CertTree := (.conflictDup 5 7 9 11)
theorem t21774_ok : checkTreeNode 12 85 9 [1,2,0,0,4,8,5,0,0,7,6] [] [] t21774 = true := by
  decide +kernel
def t21773 : CertTree := (.dual 10001 [(118,p 0xbae5a0e54931441883c718838c2),(470,p 0xbae5a0e4c8314398834518828c2),(353,p 0xbae520e448314398834518828c2)] [])
theorem t21773_ok : checkTreeNode 12 85 9 [1,2,0,8,4,0,5,0,0,7,6] [] [] t21773 = true := by
  decide +kernel
def t21772 : CertTree := (.branch false t43291 [(3,t43292),(5,t43293),(7,t43294),(8,t43295)])
theorem t21772_ok : checkTreeNode 12 85 9 [1,2,8,0,4,0,5,0,0,7,6] [] [] t21772 = true := by
  dsimp only [t21772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43291_ok,t43292_ok,t43293_ok,t43294_ok,t43295_ok]
  decide +kernel
def t21771 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t21771_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,5,0,0,7,6] [8] [] t21771 = true := by
  decide +kernel
def t21770 : CertTree := (.branch false t43286 [(2,t43287),(3,t43288),(5,t43289),(7,t43290)])
theorem t21770_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,5,0,7,8,6] [] [] t21770 = true := by
  dsimp only [t21770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43286_ok,t43287_ok,t43288_ok,t43289_ok,t43290_ok]
  decide +kernel
def t21769 : CertTree := (.dual 10000 [(833,p 0x172d4916a40a51c890628f2c518828c2),(834,p 0x5cb52478e628b1c318818c2)] [])
theorem t21769_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,5,8,7,0,6] [] [] t21769 = true := by
  decide +kernel
def t21768 : CertTree := (.dual 9999 [(833,p 0x172d492e520e210610828f2c518828c2),(834,p 0x5cb524990838b1c318818c2)] [])
theorem t21768_ok : checkTreeNode 12 85 9 [1,2,0,0,4,8,5,0,7,0,6] [] [] t21768 = true := by
  decide +kernel
def t21767 : CertTree := (.dual 9 [(1,p 0x172d492e520e4c731439882c518828c2),(1,p 0xa528318c)] [])
theorem t21767_ok : checkTreeNode 12 85 9 [1,2,0,8,4,0,5,0,7,0,6] [] [] t21767 = true := by
  decide +kernel
def t21766 : CertTree := (.dual 10000 [(833,p 0x172d492e520e44831478a41852082902),(834,p 0x172d4926420e3c73142908)] [])
theorem t21766_ok : checkTreeNode 12 85 9 [1,2,8,0,4,0,5,0,7,0,6] [] [] t21766 = true := by
  decide +kernel
def t21765 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t21765_ok : checkTreeNode 12 85 9 [1,2,0,0,4,0,5,0,7,0,6] [8] [] t21765 = true := by
  decide +kernel
def t21764 : CertTree := (.advance 4 6 t43285)
theorem t21764_ok : checkTreeNode 12 85 9 [1,2,0,0,4,5,0,0,8,7,6] [] [] t21764 = true := by
  dsimp only [t21764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43285_ok]
  decide +kernel
def t21763 : CertTree := (.advance 4 6 t43284)
theorem t21763_ok : checkTreeNode 12 85 9 [1,2,0,0,4,5,0,8,0,7,6] [] [] t21763 = true := by
  dsimp only [t21763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43284_ok]
  decide +kernel
def t21762 : CertTree := (.conflictDup 5 7 9 11)
theorem t21762_ok : checkTreeNode 12 85 9 [1,2,0,0,4,5,8,0,0,7,6] [] [] t21762 = true := by
  decide +kernel
def t21761 : CertTree := (.dual 20 [(2,p 0xbaea90730839439c834518828c2),(1,p 0xaa239ce),(1,p 0x9a239ce)] [])
theorem t21761_ok : checkTreeNode 12 85 9 [1,2,0,8,4,5,0,0,0,7,6] [] [] t21761 = true := by
  decide +kernel
def t21760 : CertTree := (.dual 40 [(1,p 0xbaeb96730a39478e41862083102),(1,p 0xbae992730839478e41862083102),(1,p 0xbae992730839468c41862083102),(3,p 0x2a89e39cc),(4,p 0x264210)] [])
theorem t21760_ok : checkTreeNode 12 85 9 [1,2,8,0,4,5,0,0,0,7,6] [] [] t21760 = true := by
  decide +kernel
def t21759 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t21759_ok : checkTreeNode 12 85 9 [1,2,0,0,4,5,0,0,0,7,6] [8] [] t21759 = true := by
  decide +kernel
def t10524 : CertTree := (.branch false t21777 [(2,t21778),(3,t21779),(5,t21780),(6,t21781),(8,t21782)])
theorem t10524_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,0,5,0,7,6] [] [] t10524 = true := by
  dsimp only [t10524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21777_ok,t21778_ok,t21779_ok,t21780_ok,t21781_ok,t21782_ok]
  decide +kernel
def t10523 : CertTree := (.dual 9 [(1,p 0x2e5a922d482a990628d2c518828c2),(1,p 0xa528318c)] [])
theorem t10523_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,0,5,7,0,6] [] [] t10523 = true := by
  decide +kernel
def t10522 : CertTree := (.dual 33 [(3,p 0x2eb96940b49c990628f34518828c2),(1,p 0x5d525281e318a1c318818c2)] [])
theorem t10522_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,7,5,0,0,6] [] [] t10522 = true := by
  decide +kernel
def t10521 : CertTree := (.dual 9 [(1,p 0x2eb96941524e610728d2c518828c2)] [])
theorem t10521_ok : checkTreeNode 12 85 8 [1,2,0,0,4,7,0,5,0,0,6] [] [] t10521 = true := by
  decide +kernel
def t10520 : CertTree := (.dual 4999 [(345,p 0x2eb9694174c8314398834518828c2),(172,p 0x2eb96941344731439882c518828c2),(345,p 0x5494a4318c)] [])
theorem t10520_ok : checkTreeNode 12 85 8 [1,2,0,7,4,0,0,5,0,0,6] [] [] t10520 = true := by
  decide +kernel
def t10519 : CertTree := (.dual 9 [(1,p 0x2eb96941544831468a41852082902),(1,p 0x5c94a479a318a)] [])
theorem t10519_ok : checkTreeNode 12 85 8 [1,2,7,0,4,0,0,5,0,0,6] [] [] t10519 = true := by
  decide +kernel
def t10518 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t10518_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,0,5,0,0,6] [7] [] t10518 = true := by
  decide +kernel
def t10517 : CertTree := (.branch false t21771 [(2,t21772),(3,t21773),(5,t21774),(7,t21775),(8,t21776)])
theorem t10517_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,5,0,0,7,6] [] [] t10517 = true := by
  dsimp only [t10517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21771_ok,t21772_ok,t21773_ok,t21774_ok,t21775_ok,t21776_ok]
  decide +kernel
def t10516 : CertTree := (.branch false t21765 [(2,t21766),(3,t21767),(5,t21768),(7,t21769),(9,t21770)])
theorem t10516_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,5,0,7,0,6] [] [] t10516 = true := by
  dsimp only [t10516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21765_ok,t21766_ok,t21767_ok,t21768_ok,t21769_ok,t21770_ok]
  decide +kernel
def t10515 : CertTree := (.dual 33 [(3,p 0x2eb96940b49c990628f34518828c2),(1,p 0x5d525281e318a1c318818c2)] [])
theorem t10515_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,5,7,0,0,6] [] [] t10515 = true := by
  decide +kernel
def t10514 : CertTree := (.dual 13 [(1,p 0x2ebae5a0e250610828f34518828c2),(1,p 0xbae890838b1c318818c2)] [])
theorem t10514_ok : checkTreeNode 12 85 8 [1,2,0,0,4,7,5,0,0,0,6] [] [] t10514 = true := by
  decide +kernel
def t10513 : CertTree := (.dual 9 [(1,p 0x2ebae520e44831439882c518828c2),(1,p 0x5494a4318c)] [])
theorem t10513_ok : checkTreeNode 12 85 8 [1,2,0,7,4,0,5,0,0,0,6] [] [] t10513 = true := by
  decide +kernel
def t10512 : CertTree := (.dual 10000 [(741,p 0x2ebaa520e44831468a41852082902),(370,p 0x2ebaa4a0e44831468a41852082902),(741,p 0x174d121071e318a),(1852,p 0x2a4a52)] [])
theorem t10512_ok : checkTreeNode 12 85 8 [1,2,7,0,4,0,5,0,0,0,6] [] [] t10512 = true := by
  decide +kernel
def t10511 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t10511_ok : checkTreeNode 12 85 8 [1,2,0,0,4,0,5,0,0,0,6] [7] [] t10511 = true := by
  decide +kernel
def t10510 : CertTree := (.branch false t21759 [(2,t21760),(3,t21761),(6,t21762),(7,t21763),(8,t21764)])
theorem t10510_ok : checkTreeNode 12 85 8 [1,2,0,0,4,5,0,0,0,7,6] [] [] t10510 = true := by
  dsimp only [t10510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21759_ok,t21760_ok,t21761_ok,t21762_ok,t21763_ok,t21764_ok]
  decide +kernel
def t10509 : CertTree := (.dual 10003 [(667,p 0x2e5a925d728e612728f34618830c2),(666,p 0x172d492678e730b1c318818c2)] [])
theorem t10509_ok : checkTreeNode 12 85 8 [1,2,0,0,4,5,0,0,7,0,6] [] [] t10509 = true := by
  decide +kernel
def t10508 : CertTree := (.dual 50 [(3,p 0x2eb96941728e612728f34618830c2),(1,p 0x2eb96941524e612728d34618828c2),(1,p 0x175494a039ce1c318818c2)] [])
theorem t10508_ok : checkTreeNode 12 85 8 [1,2,0,0,4,5,0,7,0,0,6] [] [] t10508 = true := by
  decide +kernel
def t10507 : CertTree := (.dual 16 [(1,p 0x2ebae5a0e250612828f34618830c2),(1,p 0xbae990838d1c318818c2),(1,p 0x174c842018c6),(2,p 0x5294)] [])
theorem t10507_ok : checkTreeNode 12 85 8 [1,2,0,0,4,5,7,0,0,0,6] [] [] t10507 = true := by
  decide +kernel
def t10506 : CertTree := (.dual 9997 [(833,p 0x2ebaea92730839441c834618830c2),(834,p 0xaa64210),(1666,p 0x2a4a52)] [])
theorem t10506_ok : checkTreeNode 12 85 8 [1,2,0,7,4,5,0,0,0,0,6] [] [] t10506 = true := by
  decide +kernel
def t10505 : CertTree := (.conflictDup 1 3 4 6)
theorem t10505_ok : checkTreeNode 12 85 8 [1,2,7,0,4,5,0,0,0,0,6] [] [] t10505 = true := by
  decide +kernel
def t10504 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f34518828c2),(1,p 0x5d75d320e60e728d2c418820c2),(2,p 0x5d75d120e60e728d24418820c2),(3,p 0x2eba288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t10504_ok : checkTreeNode 12 85 8 [1,2,0,0,4,5,0,0,0,0,6] [7] [] t10504 = true := by
  decide +kernel
def t4299 : CertTree := (.branch false t10518 [(2,t10519),(3,t10520),(5,t10521),(6,t10522),(8,t10523),(9,t10524)])
theorem t4299_ok : checkTreeNode 12 85 7 [1,2,0,0,4,0,0,5,0,0,6] [] [] t4299 = true := by
  dsimp only [t4299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10518_ok,t10519_ok,t10520_ok,t10521_ok,t10522_ok,t10523_ok,t10524_ok]
  decide +kernel
def t4298 : CertTree := (.dual 10000 [(833,p 0xb96b5172d282a890628d2c518828c2),(417,p 0xb96b5172d282a890628d24418820c2),(1250,p 0xb5ac318c),(3750,p 0x5ad6)] [])
theorem t4298_ok : checkTreeNode 12 85 7 [1,2,0,0,4,0,0,5,0,6,0] [] [] t4298 = true := by
  decide +kernel
def t4297 : CertTree := (.dual 10000 [(833,p 0xbae5a922d482a890628d2c518828c2),(417,p 0xbae5a922d482a890628d24418820c2),(1250,p 0x5ca528318c),(3750,p 0x5ad6)] [])
theorem t4297_ok : checkTreeNode 12 85 7 [1,2,0,0,4,0,0,5,6,0,0] [] [] t4297 = true := by
  decide +kernel
def t4296 : CertTree := (.dual 10000 [(833,p 0xbaeb96940a49c890628d2c518828c2),(417,p 0xbaeb96940a49c890628d24418820c2),(1250,p 0x5ca528318c),(3750,p 0x5ad6)] [])
theorem t4296_ok : checkTreeNode 12 85 7 [1,2,0,0,4,0,6,5,0,0,0] [] [] t4296 = true := by
  decide +kernel
def t4295 : CertTree := (.dual 9999 [(435,p 0xbaeb96941524e610728d34618828c2),(869,p 0xbaeb96941320e610728d24418820c2),(1739,p 0x2e5294)] [])
theorem t4295_ok : checkTreeNode 12 85 7 [1,2,0,0,4,6,0,5,0,0,0] [] [] t4295 = true := by
  decide +kernel
def t4294 : CertTree := (.dual 10000 [(833,p 0xbaeb96941544831431882c518828c2),(417,p 0xbaeb969415448314318824418820c2),(1250,p 0x5ca528318c),(3750,p 0x5ad6)] [])
theorem t4294_ok : checkTreeNode 12 85 7 [1,2,0,6,4,0,0,5,0,0,0] [] [] t4294 = true := by
  decide +kernel
def t4293 : CertTree := (.dual 10000 [(833,p 0xbaeb96941544831468a41852082902),(417,p 0xbaeb96941544831468841842082102),(1250,p 0x5ca528318c),(3750,p 0x5ad6)] [])
theorem t4293_ok : checkTreeNode 12 85 7 [1,2,6,0,4,0,0,5,0,0,0] [] [] t4293 = true := by
  decide +kernel
def t4292 : CertTree := (.dual 48 [(2,p 0x175d72d282e990628f34518828c2),(1,p 0x175d72d282688e628d2c418820c2),(2,p 0x175d72d282288e628d24418820c2),(3,p 0x5d72d292278c628b1c318818c2),(1,p 0x2e5a943c63182108),(15,p 0x5ad6)] [])
theorem t4292_ok : checkTreeNode 12 85 7 [1,2,0,0,4,0,0,5,0,0,0] [6] [] t4292 = true := by
  decide +kernel
def t4291 : CertTree := (.branch false t10511 [(2,t10512),(3,t10513),(5,t10514),(7,t10515),(8,t10516),(9,t10517)])
theorem t4291_ok : checkTreeNode 12 85 7 [1,2,0,0,4,0,5,0,0,0,6] [] [] t4291 = true := by
  dsimp only [t4291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10511_ok,t10512_ok,t10513_ok,t10514_ok,t10515_ok,t10516_ok,t10517_ok]
  decide +kernel
def t4290 : CertTree := (.dual 10000 [(833,p 0xb96b5175ca41c890628f2c518828c2),(278,p 0xb96b51754941c78e628b1c318818c2),(556,p 0xb96b51744841c78e628b1c318818c2)] [])
theorem t4290_ok : checkTreeNode 12 85 7 [1,2,0,0,4,0,5,0,0,6,0] [] [] t4290 = true := by
  decide +kernel
def t4289 : CertTree := (.dual 10000 [(714,p 0xbae5a925cb41c990628f34518828c2),(715,p 0xbae5a924c841c78e628b24318818c2),(1428,p 0x2e5294)] [])
theorem t4289_ok : checkTreeNode 12 85 7 [1,2,0,0,4,0,5,0,6,0,0] [] [] t4289 = true := by
  decide +kernel
def t4288 : CertTree := (.dual 10000 [(833,p 0xbaeb96940a49c890628d2c518828c2),(417,p 0xbaeb96940a49c890628d24418820c2),(1250,p 0x5ca528318c),(3750,p 0x5ad6)] [])
theorem t4288_ok : checkTreeNode 12 85 7 [1,2,0,0,4,0,5,6,0,0,0] [] [] t4288 = true := by
  decide +kernel
def t4287 : CertTree := (.dual 10000 [(294,p 0xbaebae5a0e2d061282913c718838c2),(784,p 0x5d75d5250710830d24418820c2),(197,p 0x5d75d321071083091c318818c2),(98,p 0xbaea9084091c318818c2),(490,p 0xbaa4a52),(1568,p 0x2e5294)] [])
theorem t4287_ok : checkTreeNode 12 85 7 [1,2,0,0,4,6,5,0,0,0,0] [] [] t4287 = true := by
  decide +kernel
def t4286 : CertTree := (.dual 8 [(1,p 0xbaebae520e44731439882c518820c2),(1,p 0x5ca528318c),(3,p 0x5ad6)] [])
theorem t4286_ok : checkTreeNode 12 85 7 [1,2,0,6,4,0,5,0,0,0,0] [] [] t4286 = true := by
  decide +kernel
def t4285 : CertTree := (.dual 9999 [(588,p 0xbaebae5a0e4c831478c41852082902),(294,p 0xbaebae520e44831468c41852082902),(147,p 0x2ebae890838f1cc5162906),(368,p 0x175d721081a318a),(221,p 0x175d321081a318a),(735,p 0x2e5294),(2647,p 0x5ad6)] [])
theorem t4285_ok : checkTreeNode 12 85 7 [1,2,6,0,4,0,5,0,0,0,0] [] [] t4285 = true := by
  decide +kernel
def t4284 : CertTree := (.dual 48 [(2,p 0x175d75cb41c990628f34518828c2),(1,p 0x175d75c941c88e628d2c418820c2),(2,p 0x175d75c841c88e628d24418820c2),(3,p 0x175d744841c78c628b1c318818c2),(1,p 0x172d4a1084063182108),(15,p 0x5ad6)] [])
theorem t4284_ok : checkTreeNode 12 85 7 [1,2,0,0,4,0,5,0,0,0,0] [6] [] t4284 = true := by
  decide +kernel
def t4283 : CertTree := (.branch false t10504 [(2,t10505),(3,t10506),(6,t10507),(7,t10508),(8,t10509),(9,t10510)])
theorem t4283_ok : checkTreeNode 12 85 7 [1,2,0,0,4,5,0,0,0,0,6] [] [] t4283 = true := by
  dsimp only [t4283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10504_ok,t10505_ok,t10506_ok,t10507_ok,t10508_ok,t10509_ok,t10510_ok]
  decide +kernel
def t4282 : CertTree := (.dual 10003 [(667,p 0xb96b5175d728e612728f34618830c2),(666,p 0x5cb5a8aa678e730b1c318818c2),(2000,p 0x5ad6)] [])
theorem t4282_ok : checkTreeNode 12 85 7 [1,2,0,0,4,5,0,0,0,6,0] [] [] t4282 = true := by
  decide +kernel
def t4281 : CertTree := (.dual 10003 [(667,p 0xbae5a925d728e612728f34618830c2),(666,p 0x5d729492678e730b1c318818c2),(2000,p 0x2e5294)] [])
theorem t4281_ok : checkTreeNode 12 85 7 [1,2,0,0,4,5,0,0,6,0,0] [] [] t4281 = true := by
  decide +kernel
def t4280 : CertTree := (.dual 9999 [(435,p 0xbaeb96941524e610728d34618828c2),(869,p 0xbaeb96941320e610728d24418820c2),(1739,p 0x2e5294)] [])
theorem t4280_ok : checkTreeNode 12 85 7 [1,2,0,0,4,5,0,6,0,0,0] [] [] t4280 = true := by
  decide +kernel
def t4279 : CertTree := (.dual 10000 [(294,p 0xbaebae5a0e2d061282913c718838c2),(784,p 0x5d75d5250710830d24418820c2),(197,p 0x5d75d321071083091c318818c2),(98,p 0xbaea9084091c318818c2),(490,p 0xbaa4a52),(1568,p 0x2e5294)] [])
theorem t4279_ok : checkTreeNode 12 85 7 [1,2,0,0,4,5,6,0,0,0,0] [] [] t4279 = true := by
  decide +kernel
def t4278 : CertTree := (.dual 10003 [(667,p 0xbaebaeb94730939439c834618830c2),(666,p 0x2ebaa99e39cc1c318818c2),(2000,p 0x2e5294)] [])
theorem t4278_ok : checkTreeNode 12 85 7 [1,2,0,6,4,5,0,0,0,0,0] [] [] t4278 = true := by
  decide +kernel
def t4277 : CertTree := (.conflictDup 0 3 4 6)
theorem t4277_ok : checkTreeNode 12 85 7 [1,2,6,0,4,5,0,0,0,0,0] [] [] t4277 = true := by
  decide +kernel
def t4276 : CertTree := (.dual 48 [(2,p 0x175d75d724e610728f34518828c2),(1,p 0x175d75d320e60e728d2c418820c2),(2,p 0x175d75d120e60e728d24418820c2),(3,p 0xbaeba288e730b1c318818c2),(1,p 0x2e5a9444739c2108),(15,p 0x5ad6)] [])
theorem t4276_ok : checkTreeNode 12 85 7 [1,2,0,0,4,5,0,0,0,0,0] [6] [] t4276 = true := by
  decide +kernel
def t1516 : CertTree := (.branch false t4292 [(2,t4293),(3,t4294),(5,t4295),(6,t4296),(8,t4297),(9,t4298),(10,t4299)])
theorem t1516_ok : checkTreeNode 12 85 6 [1,2,0,0,4,0,0,5,0,0,0] [] [] t1516 = true := by
  dsimp only [t1516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4292_ok,t4293_ok,t4294_ok,t4295_ok,t4296_ok,t4297_ok,t4298_ok,t4299_ok]
  decide +kernel
def t1515 : CertTree := (.branch false t4284 [(2,t4285),(3,t4286),(5,t4287),(7,t4288),(8,t4289),(9,t4290),(10,t4291)])
theorem t1515_ok : checkTreeNode 12 85 6 [1,2,0,0,4,0,5,0,0,0,0] [] [] t1515 = true := by
  dsimp only [t1515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4284_ok,t4285_ok,t4286_ok,t4287_ok,t4288_ok,t4289_ok,t4290_ok,t4291_ok]
  decide +kernel
def t1514 : CertTree := (.branch false t4276 [(2,t4277),(3,t4278),(6,t4279),(7,t4280),(8,t4281),(9,t4282),(10,t4283)])
theorem t1514_ok : checkTreeNode 12 85 6 [1,2,0,0,4,5,0,0,0,0,0] [] [] t1514 = true := by
  dsimp only [t1514, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4276_ok,t4277_ok,t4278_ok,t4279_ok,t4280_ok,t4281_ok,t4282_ok,t4283_ok]
  decide +kernel
end Pure12L85
