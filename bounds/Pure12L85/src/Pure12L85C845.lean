import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211063 : CertTree := (.conflictDup 6 8 8 11)
theorem t211063_ok : checkTreeNode 12 85 18 [1,5,9,16,8,4,17,3,7,11,2] [] [] t211063 = true := by
  decide +kernel
def t211062 : CertTree := (.dual 48 [(2,p 0xb92730839439c8),(1,p 0x4c839839ca),(2,p 0x44839839ca),(3,p 0x2239cc),(1,p 0x39ce)] [])
theorem t211062_ok : checkTreeNode 12 85 18 [1,5,9,16,8,4,0,3,7,11,2] [17] [] t211062 = true := by
  decide +kernel
def t210698 : CertTree := (.conflictDup 5 7 8 11)
theorem t210698_ok : checkTreeNode 12 85 17 [1,5,9,0,8,4,16,3,7,11,2] [] [] t210698 = true := by
  decide +kernel
def t210697 : CertTree := (.branch false t211062 [(6,t211063)])
theorem t210697_ok : checkTreeNode 12 85 17 [1,5,9,16,8,4,0,3,7,11,2] [] [] t210697 = true := by
  dsimp only [t210697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211062_ok,t211063_ok]
  decide +kernel
def t210696 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t210696_ok : checkTreeNode 12 85 17 [1,5,9,0,8,4,0,3,7,11,2] [16] [] t210696 = true := by
  decide +kernel
def t209655 : CertTree := (.branch false t210696 [(3,t210697),(6,t210698)])
theorem t209655_ok : checkTreeNode 12 85 16 [1,5,9,0,8,4,0,3,7,11,2] [] [] t209655 = true := by
  dsimp only [t209655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210696_ok,t210697_ok,t210698_ok]
  decide +kernel
def t206062 : CertTree := (.advance 0 3 t209655)
theorem t206062_ok : checkTreeNode 12 85 15 [1,5,9,0,8,4,0,3,7,11,2] [] [] t206062 = true := by
  dsimp only [t206062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209655_ok]
  decide +kernel
def t206061 : CertTree := (.conflictDup 4 7 8 11)
theorem t206061_ok : checkTreeNode 12 85 15 [1,5,0,7,11,4,9,3,14,8,2] [] [] t206061 = true := by
  decide +kernel
def t206060 : CertTree := (.conflictDup 0 4 4 8)
theorem t206060_ok : checkTreeNode 12 85 15 [1,5,14,7,11,4,9,3,0,8,2] [] [] t206060 = true := by
  decide +kernel
def t206059 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t206059_ok : checkTreeNode 12 85 15 [1,5,0,7,11,4,9,3,0,8,2] [14] [] t206059 = true := by
  decide +kernel
def t196416 : CertTree := (.advance 1 3 t206062)
theorem t196416_ok : checkTreeNode 12 85 14 [1,5,9,0,8,4,0,3,7,11,2] [] [] t196416 = true := by
  dsimp only [t196416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206062_ok]
  decide +kernel
def t196415 : CertTree := (.conflictDup 5 7 8 10)
theorem t196415_ok : checkTreeNode 12 85 14 [1,5,0,0,7,4,13,3,9,8,2] [] [] t196415 = true := by
  decide +kernel
def t196414 : CertTree := (.conflictDup 3 5 7 10)
theorem t196414_ok : checkTreeNode 12 85 14 [1,5,0,13,7,4,0,3,9,8,2] [] [] t196414 = true := by
  decide +kernel
def t196413 : CertTree := (.conflictDup 0 3 8 11)
theorem t196413_ok : checkTreeNode 12 85 14 [1,5,13,0,7,4,0,3,9,8,2] [] [] t196413 = true := by
  decide +kernel
def t196412 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t196412_ok : checkTreeNode 12 85 14 [1,5,0,0,7,4,0,3,9,8,2] [13] [] t196412 = true := by
  decide +kernel
def t196411 : CertTree := (.conflictDup 2 4 8 10)
theorem t196411_ok : checkTreeNode 12 85 14 [1,5,12,9,7,4,0,3,13,8,2] [] [] t196411 = true := by
  decide +kernel
def t196410 : CertTree := (.conflictDup 3 5 6 8)
theorem t196410_ok : checkTreeNode 12 85 14 [1,5,12,9,7,4,13,3,0,8,2] [] [] t196410 = true := by
  decide +kernel
def t196409 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t196409_ok : checkTreeNode 12 85 14 [1,5,12,9,7,4,0,3,0,8,2] [13] [] t196409 = true := by
  decide +kernel
def t196408 : CertTree := (.conflictDup 3 6 8 11)
theorem t196408_ok : checkTreeNode 12 85 14 [1,5,9,12,7,4,0,3,13,8,2] [] [] t196408 = true := by
  decide +kernel
def t196407 : CertTree := (.conflictDup 0 4 4 8)
theorem t196407_ok : checkTreeNode 12 85 14 [1,5,9,12,7,4,13,3,0,8,2] [] [] t196407 = true := by
  decide +kernel
def t196406 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t196406_ok : checkTreeNode 12 85 14 [1,5,9,12,7,4,0,3,0,8,2] [13] [] t196406 = true := by
  decide +kernel
def t196405 : CertTree := (.branch false t206059 [(2,t206060),(8,t206061)])
theorem t196405_ok : checkTreeNode 12 85 14 [1,5,0,7,11,4,9,3,0,8,2] [] [] t196405 = true := by
  dsimp only [t196405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206059_ok,t206060_ok,t206061_ok]
  decide +kernel
def t176260 : CertTree := (.advance 9 11 t196416)
theorem t176260_ok : checkTreeNode 12 85 13 [1,5,9,0,8,4,0,3,7,11,2] [] [] t176260 = true := by
  dsimp only [t176260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196416_ok]
  decide +kernel
def t176259 : CertTree := (.branch false t196412 [(2,t196413),(3,t196414),(6,t196415)])
theorem t176259_ok : checkTreeNode 12 85 13 [1,5,0,0,7,4,0,3,9,8,2] [] [] t176259 = true := by
  dsimp only [t176259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196412_ok,t196413_ok,t196414_ok,t196415_ok]
  decide +kernel
def t176258 : CertTree := (.conflictDup 3 6 8 10)
theorem t176258_ok : checkTreeNode 12 85 13 [1,5,0,9,7,4,0,3,12,8,2] [] [] t176258 = true := by
  decide +kernel
def t176257 : CertTree := (.conflictDup 3 5 5 7)
theorem t176257_ok : checkTreeNode 12 85 13 [1,5,0,9,7,4,12,3,0,8,2] [] [] t176257 = true := by
  decide +kernel
def t176256 : CertTree := (.branch false t196409 [(6,t196410),(8,t196411)])
theorem t176256_ok : checkTreeNode 12 85 13 [1,5,12,9,7,4,0,3,0,8,2] [] [] t176256 = true := by
  dsimp only [t176256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196409_ok,t196410_ok,t196411_ok]
  decide +kernel
def t176255 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t176255_ok : checkTreeNode 12 85 13 [1,5,0,9,7,4,0,3,0,8,2] [12] [] t176255 = true := by
  decide +kernel
def t176254 : CertTree := (.conflictDup 0 3 7 9)
theorem t176254_ok : checkTreeNode 12 85 13 [1,5,9,0,7,4,0,3,12,8,2] [] [] t176254 = true := by
  decide +kernel
def t176253 : CertTree := (.conflictDup 0 3 6 8)
theorem t176253_ok : checkTreeNode 12 85 13 [1,5,9,0,7,4,12,3,0,8,2] [] [] t176253 = true := by
  decide +kernel
def t176252 : CertTree := (.branch false t196406 [(6,t196407),(8,t196408)])
theorem t176252_ok : checkTreeNode 12 85 13 [1,5,9,12,7,4,0,3,0,8,2] [] [] t176252 = true := by
  dsimp only [t176252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196406_ok,t196407_ok,t196408_ok]
  decide +kernel
def t176251 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t176251_ok : checkTreeNode 12 85 13 [1,5,9,0,7,4,0,3,0,8,2] [12] [] t176251 = true := by
  decide +kernel
def t176250 : CertTree := (.advance 5 7 t196405)
theorem t176250_ok : checkTreeNode 12 85 13 [1,5,0,7,11,4,9,3,0,8,2] [] [] t176250 = true := by
  dsimp only [t176250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196405_ok]
  decide +kernel
def t176249 : CertTree := (.conflictDup 5 8 8 10)
theorem t176249_ok : checkTreeNode 12 85 13 [1,5,0,7,9,4,12,3,11,8,2] [] [] t176249 = true := by
  decide +kernel
def t176248 : CertTree := (.conflictDup 2 4 8 10)
theorem t176248_ok : checkTreeNode 12 85 13 [1,5,12,7,9,4,0,3,11,8,2] [] [] t176248 = true := by
  decide +kernel
def t176247 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t176247_ok : checkTreeNode 12 85 13 [1,5,0,7,9,4,0,3,11,8,2] [12] [] t176247 = true := by
  decide +kernel
def t176246 : CertTree := (.conflictDup 3 6 8 10)
theorem t176246_ok : checkTreeNode 12 85 13 [1,5,0,7,9,4,11,3,12,8,2] [] [] t176246 = true := by
  decide +kernel
def t176245 : CertTree := (.conflictDup 0 3 5 8)
theorem t176245_ok : checkTreeNode 12 85 13 [1,5,12,7,9,4,11,3,0,8,2] [] [] t176245 = true := by
  decide +kernel
def t176244 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t176244_ok : checkTreeNode 12 85 13 [1,5,0,7,9,4,11,3,0,8,2] [12] [] t176244 = true := by
  decide +kernel
def t142798 : CertTree := (.conflictDup 3 6 7 10)
theorem t142798_ok : checkTreeNode 12 85 12 [1,5,0,9,8,4,0,3,7,11,2] [] [] t142798 = true := by
  decide +kernel
def t142797 : CertTree := (.conflictDup 3 6 6 9)
theorem t142797_ok : checkTreeNode 12 85 12 [1,5,0,9,8,4,11,3,7,0,2] [] [] t142797 = true := by
  decide +kernel
def t142796 : CertTree := (.conflictDup 0 3 3 5)
theorem t142796_ok : checkTreeNode 12 85 12 [1,5,11,9,8,4,0,3,7,0,2] [] [] t142796 = true := by
  decide +kernel
def t142795 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t142795_ok : checkTreeNode 12 85 12 [1,5,0,9,8,4,0,3,7,0,2] [11] [] t142795 = true := by
  decide +kernel
def t142794 : CertTree := (.advance 4 6 t176260)
theorem t142794_ok : checkTreeNode 12 85 12 [1,5,9,0,8,4,0,3,7,11,2] [] [] t142794 = true := by
  dsimp only [t142794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176260_ok]
  decide +kernel
def t142793 : CertTree := (.conflictDup 1 3 6 8)
theorem t142793_ok : checkTreeNode 12 85 12 [1,5,9,0,8,4,11,3,7,0,2] [] [] t142793 = true := by
  decide +kernel
def t142792 : CertTree := (.dual 10002 [(357,p 0x5cb5245a905c939841ca),(1072,p 0x5cb5245a904c839839ca),(714,p 0x5294)] [])
theorem t142792_ok : checkTreeNode 12 85 12 [1,5,9,11,8,4,0,3,7,0,2] [] [] t142792 = true := by
  decide +kernel
def t142791 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t142791_ok : checkTreeNode 12 85 12 [1,5,9,0,8,4,0,3,7,0,2] [11] [] t142791 = true := by
  decide +kernel
def t142790 : CertTree := (.conflictDup 4 6 9 11)
theorem t142790_ok : checkTreeNode 12 85 12 [1,5,0,8,9,4,0,3,7,11,2] [] [] t142790 = true := by
  decide +kernel
def t142789 : CertTree := (.conflictDup 3 6 6 9)
theorem t142789_ok : checkTreeNode 12 85 12 [1,5,0,8,9,4,11,3,7,0,2] [] [] t142789 = true := by
  decide +kernel
def t142788 : CertTree := (.conflictDup 0 3 3 5)
theorem t142788_ok : checkTreeNode 12 85 12 [1,5,11,8,9,4,0,3,7,0,2] [] [] t142788 = true := by
  decide +kernel
def t142787 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t142787_ok : checkTreeNode 12 85 12 [1,5,0,8,9,4,0,3,7,0,2] [11] [] t142787 = true := by
  decide +kernel
def t142786 : CertTree := (.advance 7 9 t176259)
theorem t142786_ok : checkTreeNode 12 85 12 [1,5,0,0,7,4,0,3,9,8,2] [] [] t142786 = true := by
  dsimp only [t142786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176259_ok]
  decide +kernel
def t142785 : CertTree := (.branch false t176255 [(2,t176256),(6,t176257),(8,t176258)])
theorem t142785_ok : checkTreeNode 12 85 12 [1,5,0,9,7,4,0,3,0,8,2] [] [] t142785 = true := by
  dsimp only [t142785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176255_ok,t176256_ok,t176257_ok,t176258_ok]
  decide +kernel
def t142784 : CertTree := (.branch false t176251 [(3,t176252),(6,t176253),(8,t176254)])
theorem t142784_ok : checkTreeNode 12 85 12 [1,5,9,0,7,4,0,3,0,8,2] [] [] t142784 = true := by
  dsimp only [t142784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176251_ok,t176252_ok,t176253_ok,t176254_ok]
  decide +kernel
def t142783 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t142783_ok : checkTreeNode 12 85 12 [1,5,0,7,0,4,11,3,9,8,2] [] [] t142783 = true := by
  decide +kernel
def t142782 : CertTree := (.conflictDup 3 6 7 11)
theorem t142782_ok : checkTreeNode 12 85 12 [1,5,0,7,11,4,0,3,9,8,2] [] [] t142782 = true := by
  decide +kernel
def t142781 : CertTree := (.conflictDup 0 3 8 10)
theorem t142781_ok : checkTreeNode 12 85 12 [1,5,11,7,0,4,0,3,9,8,2] [] [] t142781 = true := by
  decide +kernel
def t142780 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t142780_ok : checkTreeNode 12 85 12 [1,5,0,7,0,4,0,3,9,8,2] [11] [] t142780 = true := by
  decide +kernel
def t142779 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t142779_ok : checkTreeNode 12 85 12 [1,5,0,7,0,4,9,3,11,8,2] [] [] t142779 = true := by
  decide +kernel
def t142778 : CertTree := (.advance 6 8 t176250)
theorem t142778_ok : checkTreeNode 12 85 12 [1,5,0,7,11,4,9,3,0,8,2] [] [] t142778 = true := by
  dsimp only [t142778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176250_ok]
  decide +kernel
def t142777 : CertTree := (.conflictDup 1 3 5 8)
theorem t142777_ok : checkTreeNode 12 85 12 [1,5,11,7,0,4,9,3,0,8,2] [] [] t142777 = true := by
  decide +kernel
def t142776 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t142776_ok : checkTreeNode 12 85 12 [1,5,0,7,0,4,9,3,0,8,2] [11] [] t142776 = true := by
  decide +kernel
def t142775 : CertTree := (.branch false t176247 [(2,t176248),(6,t176249)])
theorem t142775_ok : checkTreeNode 12 85 12 [1,5,0,7,9,4,0,3,11,8,2] [] [] t142775 = true := by
  dsimp only [t142775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176247_ok,t176248_ok,t176249_ok]
  decide +kernel
def t142774 : CertTree := (.branch false t176244 [(2,t176245),(8,t176246)])
theorem t142774_ok : checkTreeNode 12 85 12 [1,5,0,7,9,4,11,3,0,8,2] [] [] t142774 = true := by
  dsimp only [t142774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176244_ok,t176245_ok,t176246_ok]
  decide +kernel
def t142773 : CertTree := (.conflictDup 1 3 3 5)
theorem t142773_ok : checkTreeNode 12 85 12 [1,5,11,7,9,4,0,3,0,8,2] [] [] t142773 = true := by
  decide +kernel
def t142772 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t142772_ok : checkTreeNode 12 85 12 [1,5,0,7,9,4,0,3,0,8,2] [11] [] t142772 = true := by
  decide +kernel
def t142771 : CertTree := (.conflictDup 1 4 8 11)
theorem t142771_ok : checkTreeNode 12 85 12 [1,5,9,7,0,4,0,3,11,8,2] [] [] t142771 = true := by
  decide +kernel
def t142770 : CertTree := (.conflictDup 1 3 6 8)
theorem t142770_ok : checkTreeNode 12 85 12 [1,5,9,7,0,4,11,3,0,8,2] [] [] t142770 = true := by
  decide +kernel
def t142769 : CertTree := (.conflictDup 0 3 4 6)
theorem t142769_ok : checkTreeNode 12 85 12 [1,5,9,7,11,4,0,3,0,8,2] [] [] t142769 = true := by
  decide +kernel
def t142768 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t142768_ok : checkTreeNode 12 85 12 [1,5,9,7,0,4,0,3,0,8,2] [11] [] t142768 = true := by
  decide +kernel
def t142767 : CertTree := (.conflictDup 1 4 8 11)
theorem t142767_ok : checkTreeNode 12 85 12 [1,5,7,9,0,4,0,3,11,8,2] [] [] t142767 = true := by
  decide +kernel
def t142766 : CertTree := (.dual 1 [(1,p 0x94a4294a)] [])
theorem t142766_ok : checkTreeNode 12 85 12 [1,5,7,9,0,4,11,3,0,8,2] [] [] t142766 = true := by
  decide +kernel
def t142765 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t142765_ok : checkTreeNode 12 85 12 [1,5,7,9,11,4,0,3,0,8,2] [] [] t142765 = true := by
  decide +kernel
def t142764 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t142764_ok : checkTreeNode 12 85 12 [1,5,7,9,0,4,0,3,0,8,2] [11] [] t142764 = true := by
  decide +kernel
def t103682 : CertTree := (.branch false t142795 [(2,t142796),(6,t142797),(9,t142798)])
theorem t103682_ok : checkTreeNode 12 85 11 [1,5,0,9,8,4,0,3,7,0,2] [] [] t103682 = true := by
  dsimp only [t103682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142795_ok,t142796_ok,t142797_ok,t142798_ok]
  decide +kernel
def t103681 : CertTree := (.branch false t142791 [(3,t142792),(6,t142793),(9,t142794)])
theorem t103681_ok : checkTreeNode 12 85 11 [1,5,9,0,8,4,0,3,7,0,2] [] [] t103681 = true := by
  dsimp only [t103681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142791_ok,t142792_ok,t142793_ok,t142794_ok]
  decide +kernel
def t103680 : CertTree := (.branch false t142787 [(2,t142788),(6,t142789),(9,t142790)])
theorem t103680_ok : checkTreeNode 12 85 11 [1,5,0,8,9,4,0,3,7,0,2] [] [] t103680 = true := by
  dsimp only [t103680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142787_ok,t142788_ok,t142789_ok,t142790_ok]
  decide +kernel
def t103679 : CertTree := (.advance 4 6 t142786)
theorem t103679_ok : checkTreeNode 12 85 11 [1,5,0,0,7,4,0,3,9,8,2] [] [] t103679 = true := by
  dsimp only [t103679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142786_ok]
  decide +kernel
def t103678 : CertTree := (.advance 4 6 t142785)
theorem t103678_ok : checkTreeNode 12 85 11 [1,5,0,9,7,4,0,3,0,8,2] [] [] t103678 = true := by
  dsimp only [t103678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142785_ok]
  decide +kernel
def t103677 : CertTree := (.advance 4 6 t142784)
theorem t103677_ok : checkTreeNode 12 85 11 [1,5,9,0,7,4,0,3,0,8,2] [] [] t103677 = true := by
  dsimp only [t103677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142784_ok]
  decide +kernel
def t103676 : CertTree := (.conflictDup 7 9 9 11)
theorem t103676_ok : checkTreeNode 12 85 11 [1,5,0,8,7,4,0,3,9,10,2] [] [] t103676 = true := by
  decide +kernel
def t103675 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t103675_ok : checkTreeNode 12 85 11 [1,5,0,8,7,4,10,3,9,0,2] [] [] t103675 = true := by
  decide +kernel
def t103674 : CertTree := (.conflictDup 1 3 3 5)
theorem t103674_ok : checkTreeNode 12 85 11 [1,5,10,8,7,4,0,3,9,0,2] [] [] t103674 = true := by
  decide +kernel
def t103673 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t103673_ok : checkTreeNode 12 85 11 [1,5,0,8,7,4,0,3,9,0,2] [10] [] t103673 = true := by
  decide +kernel
def t103672 : CertTree := (.conflictDup 7 9 9 11)
theorem t103672_ok : checkTreeNode 12 85 11 [1,5,8,0,7,4,0,3,9,10,2] [] [] t103672 = true := by
  decide +kernel
def t103671 : CertTree := (.conflictDup 1 3 6 8)
theorem t103671_ok : checkTreeNode 12 85 11 [1,5,8,0,7,4,10,3,9,0,2] [] [] t103671 = true := by
  decide +kernel
def t103670 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t103670_ok : checkTreeNode 12 85 11 [1,5,8,10,7,4,0,3,9,0,2] [] [] t103670 = true := by
  decide +kernel
def t103669 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t103669_ok : checkTreeNode 12 85 11 [1,5,8,0,7,4,0,3,9,0,2] [10] [] t103669 = true := by
  decide +kernel
def t103668 : CertTree := (.branch false t142780 [(2,t142781),(4,t142782),(6,t142783)])
theorem t103668_ok : checkTreeNode 12 85 11 [1,5,0,7,0,4,0,3,9,8,2] [] [] t103668 = true := by
  dsimp only [t103668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142780_ok,t142781_ok,t142782_ok,t142783_ok]
  decide +kernel
def t103667 : CertTree := (.branch false t142776 [(2,t142777),(4,t142778),(8,t142779)])
theorem t103667_ok : checkTreeNode 12 85 11 [1,5,0,7,0,4,9,3,0,8,2] [] [] t103667 = true := by
  dsimp only [t103667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142776_ok,t142777_ok,t142778_ok,t142779_ok]
  decide +kernel
def t103666 : CertTree := (.branch false t142772 [(2,t142773),(6,t142774),(8,t142775)])
theorem t103666_ok : checkTreeNode 12 85 11 [1,5,0,7,9,4,0,3,0,8,2] [] [] t103666 = true := by
  dsimp only [t103666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142772_ok,t142773_ok,t142774_ok,t142775_ok]
  decide +kernel
def t103665 : CertTree := (.branch false t142768 [(4,t142769),(6,t142770),(8,t142771)])
theorem t103665_ok : checkTreeNode 12 85 11 [1,5,9,7,0,4,0,3,0,8,2] [] [] t103665 = true := by
  dsimp only [t103665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142768_ok,t142769_ok,t142770_ok,t142771_ok]
  decide +kernel
def t103664 : CertTree := (.conflictDup 3 6 8 11)
theorem t103664_ok : checkTreeNode 12 85 11 [1,5,0,7,9,4,0,3,8,10,2] [] [] t103664 = true := by
  decide +kernel
def t103663 : CertTree := (.conflictDup 4 6 6 8)
theorem t103663_ok : checkTreeNode 12 85 11 [1,5,0,7,9,4,10,3,8,0,2] [] [] t103663 = true := by
  decide +kernel
def t103662 : CertTree := (.conflictDup 0 3 3 5)
theorem t103662_ok : checkTreeNode 12 85 11 [1,5,10,7,9,4,0,3,8,0,2] [] [] t103662 = true := by
  decide +kernel
def t103661 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t103661_ok : checkTreeNode 12 85 11 [1,5,0,7,9,4,0,3,8,0,2] [10] [] t103661 = true := by
  decide +kernel
def t103660 : CertTree := (.conflictDup 3 6 8 10)
theorem t103660_ok : checkTreeNode 12 85 11 [1,5,0,7,8,4,0,3,10,9,2] [] [] t103660 = true := by
  decide +kernel
def t103659 : CertTree := (.dual 9997 [(109,p 0xb96940b49c524c34518828c2),(656,p 0xb96940b49c4a4c34518828c2),(109,p 0xb96940b49c4a4c2c418820c2),(55,p 0x5cb4a04a4e2c418820c2),(109,p 0x5cb4a04a4e24418820c2),(164,p 0x1c318818c2)] [])
theorem t103659_ok : checkTreeNode 12 85 11 [1,5,0,7,8,4,10,3,0,9,2] [] [] t103659 = true := by
  decide +kernel
def t103658 : CertTree := (.conflictDup 1 3 3 5)
theorem t103658_ok : checkTreeNode 12 85 11 [1,5,10,7,8,4,0,3,0,9,2] [] [] t103658 = true := by
  decide +kernel
def t103657 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t103657_ok : checkTreeNode 12 85 11 [1,5,0,7,8,4,0,3,0,9,2] [10] [] t103657 = true := by
  decide +kernel
def t103656 : CertTree := (.conflictDup 0 4 8 11)
theorem t103656_ok : checkTreeNode 12 85 11 [1,5,8,7,0,4,0,3,10,9,2] [] [] t103656 = true := by
  decide +kernel
def t103655 : CertTree := (.conflictDup 1 3 6 8)
theorem t103655_ok : checkTreeNode 12 85 11 [1,5,8,7,0,4,10,3,0,9,2] [] [] t103655 = true := by
  decide +kernel
def t103654 : CertTree := (.conflictDup 0 3 4 6)
theorem t103654_ok : checkTreeNode 12 85 11 [1,5,8,7,10,4,0,3,0,9,2] [] [] t103654 = true := by
  decide +kernel
def t103653 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t103653_ok : checkTreeNode 12 85 11 [1,5,8,7,0,4,0,3,0,9,2] [10] [] t103653 = true := by
  decide +kernel
def t103652 : CertTree := (.branch false t142764 [(4,t142765),(6,t142766),(8,t142767)])
theorem t103652_ok : checkTreeNode 12 85 11 [1,5,7,9,0,4,0,3,0,8,2] [] [] t103652 = true := by
  dsimp only [t103652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142764_ok,t142765_ok,t142766_ok,t142767_ok]
  decide +kernel
def t103651 : CertTree := (.conflictDup 0 4 8 11)
theorem t103651_ok : checkTreeNode 12 85 11 [1,5,7,8,0,4,0,3,10,9,2] [] [] t103651 = true := by
  decide +kernel
def t103650 : CertTree := (.conflictDup 0 3 6 8)
theorem t103650_ok : checkTreeNode 12 85 11 [1,5,7,8,0,4,10,3,0,9,2] [] [] t103650 = true := by
  decide +kernel
def t103649 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t103649_ok : checkTreeNode 12 85 11 [1,5,7,8,10,4,0,3,0,9,2] [] [] t103649 = true := by
  decide +kernel
def t103648 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t103648_ok : checkTreeNode 12 85 11 [1,5,7,8,0,4,0,3,0,9,2] [10] [] t103648 = true := by
  decide +kernel
def t65784 : CertTree := (.dual 4 [(1,p 0x890730d24318818c2)] [])
theorem t65784_ok : checkTreeNode 12 85 10 [1,5,0,0,8,4,0,3,7,9,2] [] [] t65784 = true := by
  decide +kernel
def t65783 : CertTree := (.conflictDup 4 6 6 8)
theorem t65783_ok : checkTreeNode 12 85 10 [1,5,0,0,8,4,9,3,7,0,2] [] [] t65783 = true := by
  decide +kernel
def t65782 : CertTree := (.advance 7 9 t103682)
theorem t65782_ok : checkTreeNode 12 85 10 [1,5,0,9,8,4,0,3,7,0,2] [] [] t65782 = true := by
  dsimp only [t65782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103682_ok]
  decide +kernel
def t65781 : CertTree := (.advance 7 9 t103681)
theorem t65781_ok : checkTreeNode 12 85 10 [1,5,9,0,8,4,0,3,7,0,2] [] [] t65781 = true := by
  dsimp only [t65781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103681_ok]
  decide +kernel
def t65780 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t65780_ok : checkTreeNode 12 85 10 [1,5,0,0,8,4,0,3,7,0,2] [9] [] t65780 = true := by
  decide +kernel
def t65779 : CertTree := (.dual 10 [(1,p 0x1320e61a314824418820c2),(1,p 0x1320e61a314824318818c2),(2,p 0x294a)] [])
theorem t65779_ok : checkTreeNode 12 85 10 [1,5,0,8,0,4,0,3,7,9,2] [] [] t65779 = true := by
  decide +kernel
def t65778 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t65778_ok : checkTreeNode 12 85 10 [1,5,0,8,0,4,9,3,7,0,2] [] [] t65778 = true := by
  decide +kernel
def t65777 : CertTree := (.advance 7 9 t103680)
theorem t65777_ok : checkTreeNode 12 85 10 [1,5,0,8,9,4,0,3,7,0,2] [] [] t65777 = true := by
  dsimp only [t65777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103680_ok]
  decide +kernel
def t65776 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t65776_ok : checkTreeNode 12 85 10 [1,5,9,8,0,4,0,3,7,0,2] [] [] t65776 = true := by
  decide +kernel
def t65775 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t65775_ok : checkTreeNode 12 85 10 [1,5,0,8,0,4,0,3,7,0,2] [9] [] t65775 = true := by
  decide +kernel
def t65774 : CertTree := (.dual 2 [(1,p 0x3c73986922106)] [])
theorem t65774_ok : checkTreeNode 12 85 10 [1,5,8,0,0,4,0,3,7,9,2] [] [] t65774 = true := by
  decide +kernel
def t65773 : CertTree := (.conflictDup 1 3 5 7)
theorem t65773_ok : checkTreeNode 12 85 10 [1,5,8,0,0,4,9,3,7,0,2] [] [] t65773 = true := by
  decide +kernel
def t65772 : CertTree := (.conflictDup 1 3 4 6)
theorem t65772_ok : checkTreeNode 12 85 10 [1,5,8,0,9,4,0,3,7,0,2] [] [] t65772 = true := by
  decide +kernel
def t65771 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t65771_ok : checkTreeNode 12 85 10 [1,5,8,9,0,4,0,3,7,0,2] [] [] t65771 = true := by
  decide +kernel
def t65770 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t65770_ok : checkTreeNode 12 85 10 [1,5,8,0,0,4,0,3,7,0,2] [9] [] t65770 = true := by
  decide +kernel
def t65769 : CertTree := (.conflictDup 5 7 9 11)
theorem t65769_ok : checkTreeNode 12 85 10 [1,5,0,8,0,4,7,3,0,9,2] [] [] t65769 = true := by
  decide +kernel
def t65768 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t65768_ok : checkTreeNode 12 85 10 [1,5,0,8,0,4,7,3,9,0,2] [] [] t65768 = true := by
  decide +kernel
def t65767 : CertTree := (.dual 9999 [(147,p 0x5d72d2816938a4984a4a34518828c2),(441,p 0x5d72d2816938a4984a4a2c518828c2),(147,p 0x2eb96940b49c4a4c2c518828c2),(736,p 0xba64a501c318818c2),(1029,p 0xb52818c6)] [])
theorem t65767_ok : checkTreeNode 12 85 10 [1,5,0,8,9,4,7,3,0,0,2] [] [] t65767 = true := by
  decide +kernel
def t65766 : CertTree := (.conflictDup 1 3 5 8)
theorem t65766_ok : checkTreeNode 12 85 10 [1,5,9,8,0,4,7,3,0,0,2] [] [] t65766 = true := by
  decide +kernel
def t65765 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t65765_ok : checkTreeNode 12 85 10 [1,5,0,8,0,4,7,3,0,0,2] [9] [] t65765 = true := by
  decide +kernel
def t65764 : CertTree := (.advance 9 11 t103679)
theorem t65764_ok : checkTreeNode 12 85 10 [1,5,0,0,7,4,0,3,9,8,2] [] [] t65764 = true := by
  dsimp only [t65764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103679_ok]
  decide +kernel
def t65763 : CertTree := (.dual 1 [(1,p 0x25291218c6)] [])
theorem t65763_ok : checkTreeNode 12 85 10 [1,5,0,0,7,4,9,3,0,8,2] [] [] t65763 = true := by
  decide +kernel
def t65762 : CertTree := (.advance 9 11 t103678)
theorem t65762_ok : checkTreeNode 12 85 10 [1,5,0,9,7,4,0,3,0,8,2] [] [] t65762 = true := by
  dsimp only [t65762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103678_ok]
  decide +kernel
def t65761 : CertTree := (.advance 9 11 t103677)
theorem t65761_ok : checkTreeNode 12 85 10 [1,5,9,0,7,4,0,3,0,8,2] [] [] t65761 = true := by
  dsimp only [t65761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103677_ok]
  decide +kernel
def t65760 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t65760_ok : checkTreeNode 12 85 10 [1,5,0,0,7,4,0,3,0,8,2] [9] [] t65760 = true := by
  decide +kernel
def t65759 : CertTree := (.conflictDup 4 6 9 11)
theorem t65759_ok : checkTreeNode 12 85 10 [1,5,0,8,7,4,0,3,0,9,2] [] [] t65759 = true := by
  decide +kernel
def t65758 : CertTree := (.branch false t103673 [(2,t103674),(6,t103675),(9,t103676)])
theorem t65758_ok : checkTreeNode 12 85 10 [1,5,0,8,7,4,0,3,9,0,2] [] [] t65758 = true := by
  dsimp only [t65758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103673_ok,t103674_ok,t103675_ok,t103676_ok]
  decide +kernel
def t65757 : CertTree := (.dual 9999 [(147,p 0x5d72d2816938a4984a4a34518828c2),(441,p 0x5d72d2816938a4984a4a2c518828c2),(147,p 0x2eb96940b49c4a4c2c518828c2),(736,p 0xba64a501c318818c2),(1029,p 0xb52818c6)] [])
theorem t65757_ok : checkTreeNode 12 85 10 [1,5,0,8,7,4,9,3,0,0,2] [] [] t65757 = true := by
  decide +kernel
def t65756 : CertTree := (.conflictDup 0 3 3 5)
theorem t65756_ok : checkTreeNode 12 85 10 [1,5,9,8,7,4,0,3,0,0,2] [] [] t65756 = true := by
  decide +kernel
def t65755 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t65755_ok : checkTreeNode 12 85 10 [1,5,0,8,7,4,0,3,0,0,2] [9] [] t65755 = true := by
  decide +kernel
def t65754 : CertTree := (.conflictDup 4 6 9 11)
theorem t65754_ok : checkTreeNode 12 85 10 [1,5,8,0,7,4,0,3,0,9,2] [] [] t65754 = true := by
  decide +kernel
def t65753 : CertTree := (.branch false t103669 [(3,t103670),(6,t103671),(9,t103672)])
theorem t65753_ok : checkTreeNode 12 85 10 [1,5,8,0,7,4,0,3,9,0,2] [] [] t65753 = true := by
  dsimp only [t65753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103669_ok,t103670_ok,t103671_ok,t103672_ok]
  decide +kernel
def t65752 : CertTree := (.conflictDup 1 3 5 7)
theorem t65752_ok : checkTreeNode 12 85 10 [1,5,8,0,7,4,9,3,0,0,2] [] [] t65752 = true := by
  decide +kernel
def t65751 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t65751_ok : checkTreeNode 12 85 10 [1,5,8,9,7,4,0,3,0,0,2] [] [] t65751 = true := by
  decide +kernel
def t65750 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839478c41852082902),(1,p 0x175cb4a0990730739468a41842082102),(2,p 0x175cb4a0890730739468841842082102),(3,p 0x2e5a524473982908),(1,p 0x16a50739c2108)] [])
theorem t65750_ok : checkTreeNode 12 85 10 [1,5,8,0,7,4,0,3,0,0,2] [9] [] t65750 = true := by
  decide +kernel
def t65749 : CertTree := (.advance 9 11 t103668)
theorem t65749_ok : checkTreeNode 12 85 10 [1,5,0,7,0,4,0,3,9,8,2] [] [] t65749 = true := by
  dsimp only [t65749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103668_ok]
  decide +kernel
def t65748 : CertTree := (.advance 9 11 t103667)
theorem t65748_ok : checkTreeNode 12 85 10 [1,5,0,7,0,4,9,3,0,8,2] [] [] t65748 = true := by
  dsimp only [t65748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103667_ok]
  decide +kernel
def t65747 : CertTree := (.advance 9 11 t103666)
theorem t65747_ok : checkTreeNode 12 85 10 [1,5,0,7,9,4,0,3,0,8,2] [] [] t65747 = true := by
  dsimp only [t65747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103666_ok]
  decide +kernel
def t65746 : CertTree := (.advance 9 11 t103665)
theorem t65746_ok : checkTreeNode 12 85 10 [1,5,9,7,0,4,0,3,0,8,2] [] [] t65746 = true := by
  dsimp only [t65746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103665_ok]
  decide +kernel
def t65745 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t65745_ok : checkTreeNode 12 85 10 [1,5,0,7,0,4,0,3,0,8,2] [9] [] t65745 = true := by
  decide +kernel
def t65744 : CertTree := (.conflictDup 7 9 9 11)
theorem t65744_ok : checkTreeNode 12 85 10 [1,5,0,7,0,4,0,3,8,9,2] [] [] t65744 = true := by
  decide +kernel
def t65743 : CertTree := (.dual 16 [(1,p 0xb96a48b5205a8e2d4626414834418820c2),(1,p 0x2e5a922d481e314824418820c2)] [])
theorem t65743_ok : checkTreeNode 12 85 10 [1,5,0,7,0,4,9,3,8,0,2] [] [] t65743 = true := by
  decide +kernel
def t65742 : CertTree := (.branch false t103661 [(2,t103662),(6,t103663),(9,t103664)])
theorem t65742_ok : checkTreeNode 12 85 10 [1,5,0,7,9,4,0,3,8,0,2] [] [] t65742 = true := by
  dsimp only [t65742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103661_ok,t103662_ok,t103663_ok,t103664_ok]
  decide +kernel
def t65741 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t65741_ok : checkTreeNode 12 85 10 [1,5,9,7,0,4,0,3,8,0,2] [] [] t65741 = true := by
  decide +kernel
def t65740 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t65740_ok : checkTreeNode 12 85 10 [1,5,0,7,0,4,0,3,8,0,2] [9] [] t65740 = true := by
  decide +kernel
def t65739 : CertTree := (.conflictDup 6 8 9 11)
theorem t65739_ok : checkTreeNode 12 85 10 [1,5,0,7,0,4,8,3,0,9,2] [] [] t65739 = true := by
  decide +kernel
def t65738 : CertTree := (.conflictDup 5 7 7 9)
theorem t65738_ok : checkTreeNode 12 85 10 [1,5,0,7,0,4,8,3,9,0,2] [] [] t65738 = true := by
  decide +kernel
def t65737 : CertTree := (.dual 9999 [(147,p 0x5d72d2816938a4984a4a34518828c2),(441,p 0x5d72d2816938a4984a4a2c518828c2),(147,p 0x2eb96940b49c4a4c2c518828c2),(736,p 0xba64a501c318818c2),(1029,p 0xb52818c6)] [])
theorem t65737_ok : checkTreeNode 12 85 10 [1,5,0,7,9,4,8,3,0,0,2] [] [] t65737 = true := by
  decide +kernel
def t65736 : CertTree := (.conflictDup 0 3 5 8)
theorem t65736_ok : checkTreeNode 12 85 10 [1,5,9,7,0,4,8,3,0,0,2] [] [] t65736 = true := by
  decide +kernel
def t65735 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t65735_ok : checkTreeNode 12 85 10 [1,5,0,7,0,4,8,3,0,0,2] [9] [] t65735 = true := by
  decide +kernel
def t65734 : CertTree := (.branch false t103657 [(2,t103658),(6,t103659),(8,t103660)])
theorem t65734_ok : checkTreeNode 12 85 10 [1,5,0,7,8,4,0,3,0,9,2] [] [] t65734 = true := by
  dsimp only [t65734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103657_ok,t103658_ok,t103659_ok,t103660_ok]
  decide +kernel
def t65733 : CertTree := (.conflictDup 4 6 7 9)
theorem t65733_ok : checkTreeNode 12 85 10 [1,5,0,7,8,4,0,3,9,0,2] [] [] t65733 = true := by
  decide +kernel
def t65732 : CertTree := (.conflictDup 4 6 6 8)
theorem t65732_ok : checkTreeNode 12 85 10 [1,5,0,7,8,4,9,3,0,0,2] [] [] t65732 = true := by
  decide +kernel
def t65731 : CertTree := (.conflictDup 0 3 3 5)
theorem t65731_ok : checkTreeNode 12 85 10 [1,5,9,7,8,4,0,3,0,0,2] [] [] t65731 = true := by
  decide +kernel
def t65730 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t65730_ok : checkTreeNode 12 85 10 [1,5,0,7,8,4,0,3,0,0,2] [9] [] t65730 = true := by
  decide +kernel
def t65729 : CertTree := (.branch false t103653 [(4,t103654),(6,t103655),(8,t103656)])
theorem t65729_ok : checkTreeNode 12 85 10 [1,5,8,7,0,4,0,3,0,9,2] [] [] t65729 = true := by
  dsimp only [t65729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103653_ok,t103654_ok,t103655_ok,t103656_ok]
  decide +kernel
def t65728 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t65728_ok : checkTreeNode 12 85 10 [1,5,8,7,0,4,0,3,9,0,2] [] [] t65728 = true := by
  decide +kernel
def t65727 : CertTree := (.conflictDup 1 3 5 7)
theorem t65727_ok : checkTreeNode 12 85 10 [1,5,8,7,0,4,9,3,0,0,2] [] [] t65727 = true := by
  decide +kernel
def t65726 : CertTree := (.conflictDup 1 3 4 6)
theorem t65726_ok : checkTreeNode 12 85 10 [1,5,8,7,9,4,0,3,0,0,2] [] [] t65726 = true := by
  decide +kernel
def t65725 : CertTree := (.dual 48 [(2,p 0x175cb4a0b9273111ca40c51852882942),(1,p 0x5d72d282641cc3c62902946),(2,p 0x2eb96941120e61e3148),(3,p 0xb9694911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t65725_ok : checkTreeNode 12 85 10 [1,5,8,7,0,4,0,3,0,0,2] [9] [] t65725 = true := by
  decide +kernel
def t65724 : CertTree := (.conflictDup 1 3 7 9)
theorem t65724_ok : checkTreeNode 12 85 10 [1,5,7,0,0,4,0,3,9,8,2] [] [] t65724 = true := by
  decide +kernel
def t65723 : CertTree := (.conflictDup 1 3 6 8)
theorem t65723_ok : checkTreeNode 12 85 10 [1,5,7,0,0,4,9,3,0,8,2] [] [] t65723 = true := by
  decide +kernel
def t65722 : CertTree := (.conflictDup 0 3 4 6)
theorem t65722_ok : checkTreeNode 12 85 10 [1,5,7,0,9,4,0,3,0,8,2] [] [] t65722 = true := by
  decide +kernel
def t65721 : CertTree := (.advance 9 11 t103652)
theorem t65721_ok : checkTreeNode 12 85 10 [1,5,7,9,0,4,0,3,0,8,2] [] [] t65721 = true := by
  dsimp only [t65721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103652_ok]
  decide +kernel
def t65720 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t65720_ok : checkTreeNode 12 85 10 [1,5,7,0,0,4,0,3,0,8,2] [9] [] t65720 = true := by
  decide +kernel
def t65719 : CertTree := (.conflictDup 7 9 9 11)
theorem t65719_ok : checkTreeNode 12 85 10 [1,5,7,0,0,4,0,3,8,9,2] [] [] t65719 = true := by
  decide +kernel
def t65718 : CertTree := (.conflictDup 1 3 6 8)
theorem t65718_ok : checkTreeNode 12 85 10 [1,5,7,0,0,4,9,3,8,0,2] [] [] t65718 = true := by
  decide +kernel
def t65717 : CertTree := (.conflictDup 0 3 4 6)
theorem t65717_ok : checkTreeNode 12 85 10 [1,5,7,0,9,4,0,3,8,0,2] [] [] t65717 = true := by
  decide +kernel
def t65716 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t65716_ok : checkTreeNode 12 85 10 [1,5,7,9,0,4,0,3,8,0,2] [] [] t65716 = true := by
  decide +kernel
def t65715 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t65715_ok : checkTreeNode 12 85 10 [1,5,7,0,0,4,0,3,8,0,2] [9] [] t65715 = true := by
  decide +kernel
def t65714 : CertTree := (.branch false t103648 [(4,t103649),(6,t103650),(8,t103651)])
theorem t65714_ok : checkTreeNode 12 85 10 [1,5,7,8,0,4,0,3,0,9,2] [] [] t65714 = true := by
  dsimp only [t65714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103648_ok,t103649_ok,t103650_ok,t103651_ok]
  decide +kernel
def t65713 : CertTree := (.conflictDup 1 3 7 9)
theorem t65713_ok : checkTreeNode 12 85 10 [1,5,7,8,0,4,0,3,9,0,2] [] [] t65713 = true := by
  decide +kernel
def t65712 : CertTree := (.conflictDup 1 3 6 8)
theorem t65712_ok : checkTreeNode 12 85 10 [1,5,7,8,0,4,9,3,0,0,2] [] [] t65712 = true := by
  decide +kernel
def t65711 : CertTree := (.conflictDup 0 3 4 6)
theorem t65711_ok : checkTreeNode 12 85 10 [1,5,7,8,9,4,0,3,0,0,2] [] [] t65711 = true := by
  decide +kernel
def t65710 : CertTree := (.dual 48 [(2,p 0x175cb4a0b9273111ca40c51852882942),(1,p 0x5d72d282641cc3c62902946),(2,p 0x2eb96941120e61e3148),(3,p 0xb9694911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t65710_ok : checkTreeNode 12 85 10 [1,5,7,8,0,4,0,3,0,0,2] [9] [] t65710 = true := by
  decide +kernel
def t35313 : CertTree := (.conflictDup 7 9 9 11)
theorem t35313_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,0,3,7,8,2] [] [] t35313 = true := by
  decide +kernel
def t35312 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t35312_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,8,3,7,0,2] [] [] t35312 = true := by
  decide +kernel
def t35311 : CertTree := (.branch false t65780 [(2,t65781),(3,t65782),(6,t65783),(9,t65784)])
theorem t35311_ok : checkTreeNode 12 85 9 [1,5,0,0,8,4,0,3,7,0,2] [] [] t35311 = true := by
  dsimp only [t35311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65780_ok,t65781_ok,t65782_ok,t65783_ok,t65784_ok]
  decide +kernel
def t35310 : CertTree := (.branch false t65775 [(2,t65776),(4,t65777),(6,t65778),(9,t65779)])
theorem t35310_ok : checkTreeNode 12 85 9 [1,5,0,8,0,4,0,3,7,0,2] [] [] t35310 = true := by
  dsimp only [t35310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65775_ok,t65776_ok,t65777_ok,t65778_ok,t65779_ok]
  decide +kernel
def t35309 : CertTree := (.branch false t65770 [(3,t65771),(4,t65772),(6,t65773),(9,t65774)])
theorem t35309_ok : checkTreeNode 12 85 9 [1,5,8,0,0,4,0,3,7,0,2] [] [] t35309 = true := by
  dsimp only [t35309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65770_ok,t65771_ok,t65772_ok,t65773_ok,t65774_ok]
  decide +kernel
def t35308 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t35308_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,0,3,7,0,2] [8] [] t35308 = true := by
  decide +kernel
def t35307 : CertTree := (.conflictDup 6 8 9 11)
theorem t35307_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,7,3,0,8,2] [] [] t35307 = true := by
  decide +kernel
def t35306 : CertTree := (.conflictDup 5 7 7 9)
theorem t35306_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,7,3,8,0,2] [] [] t35306 = true := by
  decide +kernel
def t35305 : CertTree := (.dual 10001 [(417,p 0x175cb4a05a4e2d2612929134518828c2),(208,p 0xbae5a502d2712931134518828c2),(1250,p 0x2e992940b1c318818c2),(1667,p 0x5294)] [])
theorem t35305_ok : checkTreeNode 12 85 9 [1,5,0,0,8,4,7,3,0,0,2] [] [] t35305 = true := by
  decide +kernel
def t35304 : CertTree := (.branch false t65765 [(2,t65766),(4,t65767),(8,t65768),(9,t65769)])
theorem t35304_ok : checkTreeNode 12 85 9 [1,5,0,8,0,4,7,3,0,0,2] [] [] t35304 = true := by
  dsimp only [t35304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65765_ok,t65766_ok,t65767_ok,t65768_ok,t65769_ok]
  decide +kernel
def t35303 : CertTree := (.conflictDup 0 3 5 8)
theorem t35303_ok : checkTreeNode 12 85 9 [1,5,8,0,0,4,7,3,0,0,2] [] [] t35303 = true := by
  decide +kernel
def t35302 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t35302_ok : checkTreeNode 12 85 9 [1,5,0,0,0,4,7,3,0,0,2] [8] [] t35302 = true := by
  decide +kernel
def t35301 : CertTree := (.branch false t65760 [(2,t65761),(3,t65762),(6,t65763),(8,t65764)])
theorem t35301_ok : checkTreeNode 12 85 9 [1,5,0,0,7,4,0,3,0,8,2] [] [] t35301 = true := by
  dsimp only [t35301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65760_ok,t65761_ok,t65762_ok,t65763_ok,t65764_ok]
  decide +kernel
def t35300 : CertTree := (.conflictDup 4 6 7 9)
theorem t35300_ok : checkTreeNode 12 85 9 [1,5,0,0,7,4,0,3,8,0,2] [] [] t35300 = true := by
  decide +kernel
def t35299 : CertTree := (.conflictDup 4 6 6 8)
theorem t35299_ok : checkTreeNode 12 85 9 [1,5,0,0,7,4,8,3,0,0,2] [] [] t35299 = true := by
  decide +kernel
def t35298 : CertTree := (.branch false t65755 [(2,t65756),(6,t65757),(8,t65758),(9,t65759)])
theorem t35298_ok : checkTreeNode 12 85 9 [1,5,0,8,7,4,0,3,0,0,2] [] [] t35298 = true := by
  dsimp only [t35298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65755_ok,t65756_ok,t65757_ok,t65758_ok,t65759_ok]
  decide +kernel
def t35297 : CertTree := (.branch false t65750 [(3,t65751),(6,t65752),(8,t65753),(9,t65754)])
theorem t35297_ok : checkTreeNode 12 85 9 [1,5,8,0,7,4,0,3,0,0,2] [] [] t35297 = true := by
  dsimp only [t35297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65750_ok,t65751_ok,t65752_ok,t65753_ok,t65754_ok]
  decide +kernel
def t35296 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t35296_ok : checkTreeNode 12 85 9 [1,5,0,0,7,4,0,3,0,0,2] [8] [] t35296 = true := by
  decide +kernel
def t35295 : CertTree := (.branch false t65745 [(2,t65746),(4,t65747),(6,t65748),(8,t65749)])
theorem t35295_ok : checkTreeNode 12 85 9 [1,5,0,7,0,4,0,3,0,8,2] [] [] t35295 = true := by
  dsimp only [t35295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65745_ok,t65746_ok,t65747_ok,t65748_ok,t65749_ok]
  decide +kernel
def t35294 : CertTree := (.branch false t65740 [(2,t65741),(4,t65742),(6,t65743),(9,t65744)])
theorem t35294_ok : checkTreeNode 12 85 9 [1,5,0,7,0,4,0,3,8,0,2] [] [] t35294 = true := by
  dsimp only [t35294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65740_ok,t65741_ok,t65742_ok,t65743_ok,t65744_ok]
  decide +kernel
def t35293 : CertTree := (.branch false t65735 [(2,t65736),(4,t65737),(8,t65738),(9,t65739)])
theorem t35293_ok : checkTreeNode 12 85 9 [1,5,0,7,0,4,8,3,0,0,2] [] [] t35293 = true := by
  dsimp only [t35293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65735_ok,t65736_ok,t65737_ok,t65738_ok,t65739_ok]
  decide +kernel
def t35292 : CertTree := (.branch false t65730 [(2,t65731),(6,t65732),(8,t65733),(9,t65734)])
theorem t35292_ok : checkTreeNode 12 85 9 [1,5,0,7,8,4,0,3,0,0,2] [] [] t35292 = true := by
  dsimp only [t35292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65730_ok,t65731_ok,t65732_ok,t65733_ok,t65734_ok]
  decide +kernel
def t35291 : CertTree := (.branch false t65725 [(4,t65726),(6,t65727),(8,t65728),(9,t65729)])
theorem t35291_ok : checkTreeNode 12 85 9 [1,5,8,7,0,4,0,3,0,0,2] [] [] t35291 = true := by
  dsimp only [t35291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65725_ok,t65726_ok,t65727_ok,t65728_ok,t65729_ok]
  decide +kernel
def t35290 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t35290_ok : checkTreeNode 12 85 9 [1,5,0,7,0,4,0,3,0,0,2] [8] [] t35290 = true := by
  decide +kernel
def t35289 : CertTree := (.branch false t65720 [(3,t65721),(4,t65722),(6,t65723),(8,t65724)])
theorem t35289_ok : checkTreeNode 12 85 9 [1,5,7,0,0,4,0,3,0,8,2] [] [] t35289 = true := by
  dsimp only [t35289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65720_ok,t65721_ok,t65722_ok,t65723_ok,t65724_ok]
  decide +kernel
def t35288 : CertTree := (.branch false t65715 [(3,t65716),(4,t65717),(6,t65718),(9,t65719)])
theorem t35288_ok : checkTreeNode 12 85 9 [1,5,7,0,0,4,0,3,8,0,2] [] [] t35288 = true := by
  dsimp only [t35288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65715_ok,t65716_ok,t65717_ok,t65718_ok,t65719_ok]
  decide +kernel
def t35287 : CertTree := (.conflictDup 1 3 5 7)
theorem t35287_ok : checkTreeNode 12 85 9 [1,5,7,0,0,4,8,3,0,0,2] [] [] t35287 = true := by
  decide +kernel
def t35286 : CertTree := (.conflictDup 1 3 4 6)
theorem t35286_ok : checkTreeNode 12 85 9 [1,5,7,0,8,4,0,3,0,0,2] [] [] t35286 = true := by
  decide +kernel
def t35285 : CertTree := (.branch false t65710 [(4,t65711),(6,t65712),(8,t65713),(9,t65714)])
theorem t35285_ok : checkTreeNode 12 85 9 [1,5,7,8,0,4,0,3,0,0,2] [] [] t35285 = true := by
  dsimp only [t35285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65710_ok,t65711_ok,t65712_ok,t65713_ok,t65714_ok]
  decide +kernel
def t35284 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t35284_ok : checkTreeNode 12 85 9 [1,5,7,0,0,4,0,3,0,0,2] [8] [] t35284 = true := by
  decide +kernel
def t17873 : CertTree := (.branch false t35308 [(2,t35309),(3,t35310),(4,t35311),(6,t35312),(9,t35313)])
theorem t17873_ok : checkTreeNode 12 85 8 [1,5,0,0,0,4,0,3,7,0,2] [] [] t17873 = true := by
  dsimp only [t17873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35308_ok,t35309_ok,t35310_ok,t35311_ok,t35312_ok,t35313_ok]
  decide +kernel
def t17872 : CertTree := (.branch false t35302 [(2,t35303),(3,t35304),(4,t35305),(8,t35306),(9,t35307)])
theorem t17872_ok : checkTreeNode 12 85 8 [1,5,0,0,0,4,7,3,0,0,2] [] [] t17872 = true := by
  dsimp only [t17872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35302_ok,t35303_ok,t35304_ok,t35305_ok,t35306_ok,t35307_ok]
  decide +kernel
def t17871 : CertTree := (.branch false t35296 [(2,t35297),(3,t35298),(6,t35299),(8,t35300),(9,t35301)])
theorem t17871_ok : checkTreeNode 12 85 8 [1,5,0,0,7,4,0,3,0,0,2] [] [] t17871 = true := by
  dsimp only [t17871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35296_ok,t35297_ok,t35298_ok,t35299_ok,t35300_ok,t35301_ok]
  decide +kernel
def t17870 : CertTree := (.branch false t35290 [(2,t35291),(4,t35292),(6,t35293),(8,t35294),(9,t35295)])
theorem t17870_ok : checkTreeNode 12 85 8 [1,5,0,7,0,4,0,3,0,0,2] [] [] t17870 = true := by
  dsimp only [t17870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35290_ok,t35291_ok,t35292_ok,t35293_ok,t35294_ok,t35295_ok]
  decide +kernel
def t17869 : CertTree := (.branch false t35284 [(3,t35285),(4,t35286),(6,t35287),(8,t35288),(9,t35289)])
theorem t17869_ok : checkTreeNode 12 85 8 [1,5,7,0,0,4,0,3,0,0,2] [] [] t17869 = true := by
  dsimp only [t17869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35284_ok,t35285_ok,t35286_ok,t35287_ok,t35288_ok,t35289_ok]
  decide +kernel
end Pure12L85
