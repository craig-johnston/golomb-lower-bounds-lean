import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207590 : CertTree := (.conflictDup 3 5 7 9)
theorem t207590_ok : checkTreeNode 12 85 15 [5,1,0,10,8,12,3,14,4,7,2] [] [] t207590 = true := by
  decide +kernel
def t207589 : CertTree := (.conflictDup 1 3 5 7)
theorem t207589_ok : checkTreeNode 12 85 15 [5,1,14,10,8,12,3,0,4,7,2] [] [] t207589 = true := by
  decide +kernel
def t207588 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207588_ok : checkTreeNode 12 85 15 [5,1,0,10,8,12,3,0,4,7,2] [14] [] t207588 = true := by
  decide +kernel
def t207587 : CertTree := (.conflictDup 3 6 7 10)
theorem t207587_ok : checkTreeNode 12 85 15 [5,1,0,8,12,7,3,14,4,9,2] [] [] t207587 = true := by
  decide +kernel
def t207586 : CertTree := (.conflictDup 1 3 8 11)
theorem t207586_ok : checkTreeNode 12 85 15 [5,1,14,8,12,7,3,0,4,9,2] [] [] t207586 = true := by
  decide +kernel
def t207585 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t207585_ok : checkTreeNode 12 85 15 [5,1,0,8,12,7,3,0,4,9,2] [14] [] t207585 = true := by
  decide +kernel
def t200683 : CertTree := (.branch false t207588 [(2,t207589),(7,t207590)])
theorem t200683_ok : checkTreeNode 12 85 14 [5,1,0,10,8,12,3,0,4,7,2] [] [] t200683 = true := by
  dsimp only [t200683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207588_ok,t207589_ok,t207590_ok]
  decide +kernel
def t200682 : CertTree := (.branch false t207585 [(2,t207586),(7,t207587)])
theorem t200682_ok : checkTreeNode 12 85 14 [5,1,0,8,12,7,3,0,4,9,2] [] [] t200682 = true := by
  dsimp only [t200682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207585_ok,t207586_ok,t207587_ok]
  decide +kernel
def t184589 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t184589_ok : checkTreeNode 12 85 13 [5,1,0,10,8,0,3,12,4,7,2] [] [] t184589 = true := by
  decide +kernel
def t184588 : CertTree := (.advance 8 11 t200683)
theorem t184588_ok : checkTreeNode 12 85 13 [5,1,0,10,8,12,3,0,4,7,2] [] [] t184588 = true := by
  dsimp only [t184588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200683_ok]
  decide +kernel
def t184587 : CertTree := (.conflictDup 1 3 8 11)
theorem t184587_ok : checkTreeNode 12 85 13 [5,1,12,10,8,0,3,0,4,7,2] [] [] t184587 = true := by
  decide +kernel
def t184586 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t184586_ok : checkTreeNode 12 85 13 [5,1,0,10,8,0,3,0,4,7,2] [12] [] t184586 = true := by
  decide +kernel
def t184585 : CertTree := (.conflictDup 6 8 8 11)
theorem t184585_ok : checkTreeNode 12 85 13 [5,1,0,8,0,7,3,12,4,9,2] [] [] t184585 = true := by
  decide +kernel
def t184584 : CertTree := (.advance 8 10 t200682)
theorem t184584_ok : checkTreeNode 12 85 13 [5,1,0,8,12,7,3,0,4,9,2] [] [] t184584 = true := by
  dsimp only [t184584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200682_ok]
  decide +kernel
def t184583 : CertTree := (.conflictDup 1 3 8 10)
theorem t184583_ok : checkTreeNode 12 85 13 [5,1,12,8,0,7,3,0,4,9,2] [] [] t184583 = true := by
  decide +kernel
def t184582 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t184582_ok : checkTreeNode 12 85 13 [5,1,0,8,0,7,3,0,4,9,2] [12] [] t184582 = true := by
  decide +kernel
def t155135 : CertTree := (.branch false t184586 [(2,t184587),(5,t184588),(7,t184589)])
theorem t155135_ok : checkTreeNode 12 85 12 [5,1,0,10,8,0,3,0,4,7,2] [] [] t155135 = true := by
  dsimp only [t155135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184586_ok,t184587_ok,t184588_ok,t184589_ok]
  decide +kernel
def t155134 : CertTree := (.branch false t184582 [(2,t184583),(4,t184584),(7,t184585)])
theorem t155134_ok : checkTreeNode 12 85 12 [5,1,0,8,0,7,3,0,4,9,2] [] [] t155134 = true := by
  dsimp only [t155134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184582_ok,t184583_ok,t184584_ok,t184585_ok]
  decide +kernel
def t155133 : CertTree := (.conflictDup 6 8 8 11)
theorem t155133_ok : checkTreeNode 12 85 12 [5,1,0,9,7,0,3,11,4,8,2] [] [] t155133 = true := by
  decide +kernel
def t155132 : CertTree := (.conflictDup 5 7 8 11)
theorem t155132_ok : checkTreeNode 12 85 12 [5,1,0,9,7,11,3,0,4,8,2] [] [] t155132 = true := by
  decide +kernel
def t155131 : CertTree := (.conflictDup 1 3 8 10)
theorem t155131_ok : checkTreeNode 12 85 12 [5,1,11,9,7,0,3,0,4,8,2] [] [] t155131 = true := by
  decide +kernel
def t155130 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t155130_ok : checkTreeNode 12 85 12 [5,1,0,9,7,0,3,0,4,8,2] [11] [] t155130 = true := by
  decide +kernel
def t155129 : CertTree := (.conflictDup 6 8 8 11)
theorem t155129_ok : checkTreeNode 12 85 12 [5,1,0,7,9,0,3,11,4,8,2] [] [] t155129 = true := by
  decide +kernel
def t155128 : CertTree := (.conflictDup 5 7 8 11)
theorem t155128_ok : checkTreeNode 12 85 12 [5,1,0,7,9,11,3,0,4,8,2] [] [] t155128 = true := by
  decide +kernel
def t155127 : CertTree := (.conflictDup 1 3 8 10)
theorem t155127_ok : checkTreeNode 12 85 12 [5,1,11,7,9,0,3,0,4,8,2] [] [] t155127 = true := by
  decide +kernel
def t155126 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t155126_ok : checkTreeNode 12 85 12 [5,1,0,7,9,0,3,0,4,8,2] [11] [] t155126 = true := by
  decide +kernel
def t115226 : CertTree := (.dual 3 [(1,p 0x88e730d1c318818c2)] [])
theorem t115226_ok : checkTreeNode 12 85 11 [5,1,0,0,4,8,0,3,10,7,2] [] [] t115226 = true := by
  decide +kernel
def t115225 : CertTree := (.dual 10001 [(645,p 0x5cb4a05a4e292612929134618828c2),(323,p 0x172d2812938d24418818c2),(645,p 0xe18c4)] [])
theorem t115225_ok : checkTreeNode 12 85 11 [5,1,0,0,4,8,10,3,0,7,2] [] [] t115225 = true := by
  decide +kernel
def t115224 : CertTree := (.dual 20 [(1,p 0x5cb4a0b92730939441c834618830c2),(1,p 0x2e5a504c839841ca2c518820c2)] [])
theorem t115224_ok : checkTreeNode 12 85 11 [5,1,0,10,4,8,0,3,0,7,2] [] [] t115224 = true := by
  decide +kernel
def t115223 : CertTree := (.dual 9 [(1,p 0x5cb4a0990730839468a41852082102),(1,p 0x992940839c2108)] [])
theorem t115223_ok : checkTreeNode 12 85 11 [5,1,10,0,4,8,0,3,0,7,2] [] [] t115223 = true := by
  decide +kernel
def t115222 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t115222_ok : checkTreeNode 12 85 11 [5,1,0,0,4,8,0,3,0,7,2] [10] [] t115222 = true := by
  decide +kernel
def t115085 : CertTree := (.conflictDup 6 8 8 11)
theorem t115085_ok : checkTreeNode 12 85 11 [5,1,0,0,8,0,3,10,4,7,2] [] [] t115085 = true := by
  decide +kernel
def t115084 : CertTree := (.conflictDup 5 7 8 11)
theorem t115084_ok : checkTreeNode 12 85 11 [5,1,0,0,8,10,3,0,4,7,2] [] [] t115084 = true := by
  decide +kernel
def t115083 : CertTree := (.advance 8 10 t155135)
theorem t115083_ok : checkTreeNode 12 85 11 [5,1,0,10,8,0,3,0,4,7,2] [] [] t115083 = true := by
  dsimp only [t115083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155135_ok]
  decide +kernel
def t115082 : CertTree := (.conflictDup 1 3 8 10)
theorem t115082_ok : checkTreeNode 12 85 11 [5,1,10,0,8,0,3,0,4,7,2] [] [] t115082 = true := by
  decide +kernel
def t115081 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t115081_ok : checkTreeNode 12 85 11 [5,1,0,0,8,0,3,0,4,7,2] [10] [] t115081 = true := by
  decide +kernel
def t115080 : CertTree := (.advance 9 11 t155134)
theorem t115080_ok : checkTreeNode 12 85 11 [5,1,0,8,0,7,3,0,4,9,2] [] [] t115080 = true := by
  dsimp only [t115080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155134_ok]
  decide +kernel
def t115079 : CertTree := (.branch false t155130 [(2,t155131),(5,t155132),(7,t155133)])
theorem t115079_ok : checkTreeNode 12 85 11 [5,1,0,9,7,0,3,0,4,8,2] [] [] t115079 = true := by
  dsimp only [t115079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155130_ok,t155131_ok,t155132_ok,t155133_ok]
  decide +kernel
def t115078 : CertTree := (.branch false t155126 [(2,t155127),(5,t155128),(7,t155129)])
theorem t115078_ok : checkTreeNode 12 85 11 [5,1,0,7,9,0,3,0,4,8,2] [] [] t115078 = true := by
  dsimp only [t115078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155126_ok,t155127_ok,t155128_ok,t155129_ok]
  decide +kernel
def t75985 : CertTree := (.branch false t115222 [(2,t115223),(3,t115224),(6,t115225),(8,t115226)])
theorem t75985_ok : checkTreeNode 12 85 10 [5,1,0,0,4,8,0,3,0,7,2] [] [] t75985 = true := by
  dsimp only [t75985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115222_ok,t115223_ok,t115224_ok,t115225_ok,t115226_ok]
  decide +kernel
def t75875 : CertTree := (.branch false t115081 [(2,t115082),(3,t115083),(5,t115084),(7,t115085)])
theorem t75875_ok : checkTreeNode 12 85 10 [5,1,0,0,8,0,3,0,4,7,2] [] [] t75875 = true := by
  dsimp only [t75875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115081_ok,t115082_ok,t115083_ok,t115084_ok,t115085_ok]
  decide +kernel
def t75874 : CertTree := (.advance 5 7 t115080)
theorem t75874_ok : checkTreeNode 12 85 10 [5,1,0,8,0,7,3,0,4,9,2] [] [] t75874 = true := by
  dsimp only [t75874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115080_ok]
  decide +kernel
def t75873 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t75873_ok : checkTreeNode 12 85 10 [5,1,0,8,0,7,3,9,4,0,2] [] [] t75873 = true := by
  decide +kernel
def t75872 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(1666,p 0x5a94)] [])
theorem t75872_ok : checkTreeNode 12 85 10 [5,1,0,8,9,7,3,0,4,0,2] [] [] t75872 = true := by
  decide +kernel
def t75871 : CertTree := (.conflictDup 1 3 5 7)
theorem t75871_ok : checkTreeNode 12 85 10 [5,1,9,8,0,7,3,0,4,0,2] [] [] t75871 = true := by
  decide +kernel
def t75870 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t75870_ok : checkTreeNode 12 85 10 [5,1,0,8,0,7,3,0,4,0,2] [9] [] t75870 = true := by
  decide +kernel
def t75869 : CertTree := (.conflictDup 6 8 8 10)
theorem t75869_ok : checkTreeNode 12 85 10 [5,1,0,0,7,0,3,9,4,8,2] [] [] t75869 = true := by
  decide +kernel
def t75868 : CertTree := (.conflictDup 5 7 8 10)
theorem t75868_ok : checkTreeNode 12 85 10 [5,1,0,0,7,9,3,0,4,8,2] [] [] t75868 = true := by
  decide +kernel
def t75867 : CertTree := (.advance 9 11 t115079)
theorem t75867_ok : checkTreeNode 12 85 10 [5,1,0,9,7,0,3,0,4,8,2] [] [] t75867 = true := by
  dsimp only [t75867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115079_ok]
  decide +kernel
def t75866 : CertTree := (.conflictDup 1 3 9 11)
theorem t75866_ok : checkTreeNode 12 85 10 [5,1,9,0,7,0,3,0,4,8,2] [] [] t75866 = true := by
  decide +kernel
def t75865 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t75865_ok : checkTreeNode 12 85 10 [5,1,0,0,7,0,3,0,4,8,2] [9] [] t75865 = true := by
  decide +kernel
def t75864 : CertTree := (.conflictDup 3 5 8 11)
theorem t75864_ok : checkTreeNode 12 85 10 [5,1,0,8,7,0,3,0,4,9,2] [] [] t75864 = true := by
  decide +kernel
def t75863 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t75863_ok : checkTreeNode 12 85 10 [5,1,0,8,7,0,3,9,4,0,2] [] [] t75863 = true := by
  decide +kernel
def t75862 : CertTree := (.dual 15 [(1,p 0xb96a4972d0716830941442083c718838c2)] [])
theorem t75862_ok : checkTreeNode 12 85 10 [5,1,0,8,7,9,3,0,4,0,2] [] [] t75862 = true := by
  decide +kernel
def t75861 : CertTree := (.conflictDup 0 3 3 5)
theorem t75861_ok : checkTreeNode 12 85 10 [5,1,9,8,7,0,3,0,4,0,2] [] [] t75861 = true := by
  decide +kernel
def t75860 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t75860_ok : checkTreeNode 12 85 10 [5,1,0,8,7,0,3,0,4,0,2] [9] [] t75860 = true := by
  decide +kernel
def t75859 : CertTree := (.conflictDup 6 8 8 10)
theorem t75859_ok : checkTreeNode 12 85 10 [5,1,0,7,0,0,3,9,4,8,2] [] [] t75859 = true := by
  decide +kernel
def t75858 : CertTree := (.conflictDup 5 7 8 10)
theorem t75858_ok : checkTreeNode 12 85 10 [5,1,0,7,0,9,3,0,4,8,2] [] [] t75858 = true := by
  decide +kernel
def t75857 : CertTree := (.advance 9 11 t115078)
theorem t75857_ok : checkTreeNode 12 85 10 [5,1,0,7,9,0,3,0,4,8,2] [] [] t75857 = true := by
  dsimp only [t75857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115078_ok]
  decide +kernel
def t75856 : CertTree := (.conflictDup 1 3 9 11)
theorem t75856_ok : checkTreeNode 12 85 10 [5,1,9,7,0,0,3,0,4,8,2] [] [] t75856 = true := by
  decide +kernel
def t75855 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t75855_ok : checkTreeNode 12 85 10 [5,1,0,7,0,0,3,0,4,8,2] [9] [] t75855 = true := by
  decide +kernel
def t75854 : CertTree := (.conflictDup 5 7 9 11)
theorem t75854_ok : checkTreeNode 12 85 10 [5,1,0,7,0,8,3,0,4,9,2] [] [] t75854 = true := by
  decide +kernel
def t75853 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t75853_ok : checkTreeNode 12 85 10 [5,1,0,7,0,8,3,9,4,0,2] [] [] t75853 = true := by
  decide +kernel
def t75852 : CertTree := (.dual 10005 [(667,p 0xb96a4972d0716830941442083c718838c2),(1666,p 0x5a94)] [])
theorem t75852_ok : checkTreeNode 12 85 10 [5,1,0,7,9,8,3,0,4,0,2] [] [] t75852 = true := by
  decide +kernel
def t75851 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e3148),(1666,p 0x16a508420294a)] [])
theorem t75851_ok : checkTreeNode 12 85 10 [5,1,9,7,0,8,3,0,4,0,2] [] [] t75851 = true := by
  decide +kernel
def t75850 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t75850_ok : checkTreeNode 12 85 10 [5,1,0,7,0,8,3,0,4,0,2] [9] [] t75850 = true := by
  decide +kernel
def t75849 : CertTree := (.conflictDup 3 5 8 11)
theorem t75849_ok : checkTreeNode 12 85 10 [5,1,0,7,8,0,3,0,4,9,2] [] [] t75849 = true := by
  decide +kernel
def t75848 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e4c8314398834518828c2),(1,p 0x5cb5245a9044731431882c418820c2),(2,p 0x5cb5245a90447314318824418820c2),(3,p 0x172d491e318a1c318818c2),(1,p 0xb528318c)] [])
theorem t75848_ok : checkTreeNode 12 85 10 [5,1,0,7,8,0,3,9,4,0,2] [] [] t75848 = true := by
  decide +kernel
def t75847 : CertTree := (.dual 15 [(1,p 0xb96a4972d0716830941442083c718838c2)] [])
theorem t75847_ok : checkTreeNode 12 85 10 [5,1,0,7,8,9,3,0,4,0,2] [] [] t75847 = true := by
  decide +kernel
def t75846 : CertTree := (.conflictDup 0 3 3 5)
theorem t75846_ok : checkTreeNode 12 85 10 [5,1,9,7,8,0,3,0,4,0,2] [] [] t75846 = true := by
  decide +kernel
def t75845 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t75845_ok : checkTreeNode 12 85 10 [5,1,0,7,8,0,3,0,4,0,2] [9] [] t75845 = true := by
  decide +kernel
def t40990 : CertTree := (.dual 4 [(1,p 0x1134631458e18c4),(1,p 0xf34631458e18c4)] [])
theorem t40990_ok : checkTreeNode 12 85 9 [5,1,0,0,4,0,0,3,8,7,2] [] [] t40990 = true := by
  decide +kernel
def t40989 : CertTree := (.dual 20 [(2,p 0xb96940b49c990628f2c518828c2),(1,p 0xd18c50e18c4)] [])
theorem t40989_ok : checkTreeNode 12 85 9 [5,1,0,0,4,0,8,3,0,7,2] [] [] t40989 = true := by
  decide +kernel
def t40988 : CertTree := (.advance 9 11 t75985)
theorem t40988_ok : checkTreeNode 12 85 9 [5,1,0,0,4,8,0,3,0,7,2] [] [] t40988 = true := by
  dsimp only [t40988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75985_ok]
  decide +kernel
def t40987 : CertTree := (.dual 10001 [(556,p 0xb9694174c8314398834518828c2),(555,p 0xb96941344831431882c518820c2),(278,p 0x1325281a318a)] [])
theorem t40987_ok : checkTreeNode 12 85 9 [5,1,0,8,4,0,0,3,0,7,2] [] [] t40987 = true := by
  decide +kernel
def t40986 : CertTree := (.conflictDup 1 3 9 11)
theorem t40986_ok : checkTreeNode 12 85 9 [5,1,8,0,4,0,0,3,0,7,2] [] [] t40986 = true := by
  decide +kernel
def t40985 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t40985_ok : checkTreeNode 12 85 9 [5,1,0,0,4,0,0,3,0,7,2] [8] [] t40985 = true := by
  decide +kernel
def t40913 : CertTree := (.conflictDup 6 8 8 10)
theorem t40913_ok : checkTreeNode 12 85 9 [5,1,0,0,0,0,3,8,4,7,2] [] [] t40913 = true := by
  decide +kernel
def t40912 : CertTree := (.conflictDup 5 7 8 10)
theorem t40912_ok : checkTreeNode 12 85 9 [5,1,0,0,0,8,3,0,4,7,2] [] [] t40912 = true := by
  decide +kernel
def t40911 : CertTree := (.advance 9 11 t75875)
theorem t40911_ok : checkTreeNode 12 85 9 [5,1,0,0,8,0,3,0,4,7,2] [] [] t40911 = true := by
  dsimp only [t40911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75875_ok]
  decide +kernel
def t40910 : CertTree := (.dual 10 [(1,p 0x5cb41c99e39482c518820c2),(1,p 0xf14a50e18c4),(1,p 0x294a)] [])
theorem t40910_ok : checkTreeNode 12 85 9 [5,1,0,8,0,0,3,0,4,7,2] [] [] t40910 = true := by
  decide +kernel
def t40909 : CertTree := (.conflictDup 1 3 9 11)
theorem t40909_ok : checkTreeNode 12 85 9 [5,1,8,0,0,0,3,0,4,7,2] [] [] t40909 = true := by
  decide +kernel
def t40908 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t40908_ok : checkTreeNode 12 85 9 [5,1,0,0,0,0,3,0,4,7,2] [8] [] t40908 = true := by
  decide +kernel
def t40907 : CertTree := (.conflictDup 5 7 9 11)
theorem t40907_ok : checkTreeNode 12 85 9 [5,1,0,0,0,7,3,0,4,8,2] [] [] t40907 = true := by
  decide +kernel
def t40906 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t40906_ok : checkTreeNode 12 85 9 [5,1,0,0,0,7,3,8,4,0,2] [] [] t40906 = true := by
  decide +kernel
def t40905 : CertTree := (.dual 9998 [(333,p 0x172d492e5a0e2d061282913c718838c2),(1000,p 0x5cb524990838d1c318818c2),(667,p 0x5cb524990838b1c318818c2)] [])
theorem t40905_ok : checkTreeNode 12 85 9 [5,1,0,0,8,7,3,0,4,0,2] [] [] t40905 = true := by
  decide +kernel
def t40904 : CertTree := (.branch false t75870 [(2,t75871),(4,t75872),(7,t75873),(9,t75874)])
theorem t40904_ok : checkTreeNode 12 85 9 [5,1,0,8,0,7,3,0,4,0,2] [] [] t40904 = true := by
  dsimp only [t40904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75870_ok,t75871_ok,t75872_ok,t75873_ok,t75874_ok]
  decide +kernel
def t40903 : CertTree := (.dual 10000 [(385,p 0x172d49264a0e25061e68841842082102),(769,p 0x172d49264a0e21061e68841842082102),(384,p 0xb96a493250710830f24420c2104),(1154,p 0x5a9421081a2108),(770,p 0x5a942108162108)] [])
theorem t40903_ok : checkTreeNode 12 85 9 [5,1,8,0,0,7,3,0,4,0,2] [] [] t40903 = true := by
  decide +kernel
def t40902 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t40902_ok : checkTreeNode 12 85 9 [5,1,0,0,0,7,3,0,4,0,2] [8] [] t40902 = true := by
  decide +kernel
def t40901 : CertTree := (.branch false t75865 [(2,t75866),(3,t75867),(5,t75868),(7,t75869)])
theorem t40901_ok : checkTreeNode 12 85 9 [5,1,0,0,7,0,3,0,4,8,2] [] [] t40901 = true := by
  dsimp only [t40901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75865_ok,t75866_ok,t75867_ok,t75868_ok,t75869_ok]
  decide +kernel
def t40900 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c990628f34518828c2),(1,p 0xb96a48b52088e628d2c418820c2),(2,p 0xb96a48b52088e628d24418820c2),(3,p 0x5cb52478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t40900_ok : checkTreeNode 12 85 9 [5,1,0,0,7,0,3,8,4,0,2] [] [] t40900 = true := by
  decide +kernel
def t40899 : CertTree := (.dual 9998 [(333,p 0x172d492e5a0e2d061282913c718838c2),(1000,p 0x5cb524990838d1c318818c2),(667,p 0x5cb524990838b1c318818c2)] [])
theorem t40899_ok : checkTreeNode 12 85 9 [5,1,0,0,7,8,3,0,4,0,2] [] [] t40899 = true := by
  decide +kernel
def t40898 : CertTree := (.branch false t75860 [(2,t75861),(5,t75862),(7,t75863),(9,t75864)])
theorem t40898_ok : checkTreeNode 12 85 9 [5,1,0,8,7,0,3,0,4,0,2] [] [] t40898 = true := by
  dsimp only [t40898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75860_ok,t75861_ok,t75862_ok,t75863_ok,t75864_ok]
  decide +kernel
def t40897 : CertTree := (.dual 4 [(1,p 0xb96a49325071e398a2c420c2104)] [])
theorem t40897_ok : checkTreeNode 12 85 9 [5,1,8,0,7,0,3,0,4,0,2] [] [] t40897 = true := by
  decide +kernel
def t40896 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t40896_ok : checkTreeNode 12 85 9 [5,1,0,0,7,0,3,0,4,0,2] [8] [] t40896 = true := by
  decide +kernel
def t40895 : CertTree := (.branch false t75855 [(2,t75856),(4,t75857),(5,t75858),(7,t75859)])
theorem t40895_ok : checkTreeNode 12 85 9 [5,1,0,7,0,0,3,0,4,8,2] [] [] t40895 = true := by
  dsimp only [t40895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75855_ok,t75856_ok,t75857_ok,t75858_ok,t75859_ok]
  decide +kernel
def t40894 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c9a2394834518828c2),(1,p 0xb96a48b52089e31482c418820c2),(2,p 0xb96a48b52089e314824418820c2),(3,p 0x5cb52479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t40894_ok : checkTreeNode 12 85 9 [5,1,0,7,0,0,3,8,4,0,2] [] [] t40894 = true := by
  decide +kernel
def t40893 : CertTree := (.branch false t75850 [(2,t75851),(4,t75852),(7,t75853),(9,t75854)])
theorem t40893_ok : checkTreeNode 12 85 9 [5,1,0,7,0,8,3,0,4,0,2] [] [] t40893 = true := by
  dsimp only [t40893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75850_ok,t75851_ok,t75852_ok,t75853_ok,t75854_ok]
  decide +kernel
def t40892 : CertTree := (.branch false t75845 [(2,t75846),(5,t75847),(7,t75848),(9,t75849)])
theorem t40892_ok : checkTreeNode 12 85 9 [5,1,0,7,8,0,3,0,4,0,2] [] [] t40892 = true := by
  dsimp only [t40892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75845_ok,t75846_ok,t75847_ok,t75848_ok,t75849_ok]
  decide +kernel
def t40891 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4d11ca40c51852882942),(1,p 0x5cb524b9283913c62902946),(2,p 0x2e5a925c841c89e3148),(3,p 0x2e5a9244841c79a2948),(1,p 0x5a9421081a294a)] [])
theorem t40891_ok : checkTreeNode 12 85 9 [5,1,8,7,0,0,3,0,4,0,2] [] [] t40891 = true := by
  decide +kernel
def t40890 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t40890_ok : checkTreeNode 12 85 9 [5,1,0,7,0,0,3,0,4,0,2] [8] [] t40890 = true := by
  decide +kernel
def t20131 : CertTree := (.branch false t40985 [(2,t40986),(3,t40987),(5,t40988),(6,t40989),(8,t40990)])
theorem t20131_ok : checkTreeNode 12 85 8 [5,1,0,0,4,0,0,3,0,7,2] [] [] t20131 = true := by
  dsimp only [t20131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40985_ok,t40986_ok,t40987_ok,t40988_ok,t40989_ok,t40990_ok]
  decide +kernel
def t20130 : CertTree := (.dual 25 [(1,p 0x2e5a922d482a990628d2c518820c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482688c628d24418818c2)] [])
theorem t20130_ok : checkTreeNode 12 85 8 [5,1,0,0,4,0,0,3,7,0,2] [] [] t20130 = true := by
  decide +kernel
def t20129 : CertTree := (.dual 9999 [(952,p 0x2eb96940b49c990628f2c518828c2),(159,p 0x5c94a488e62891c318818c2),(318,p 0x1725290e63091c318818c2)] [])
theorem t20129_ok : checkTreeNode 12 85 8 [5,1,0,0,4,0,7,3,0,0,2] [] [] t20129 = true := by
  decide +kernel
def t20128 : CertTree := (.dual 10003 [(952,p 0x2eb96941320e610728d2c518820c2),(477,p 0x2eb96941320e610728d24418818c2)] [])
theorem t20128_ok : checkTreeNode 12 85 8 [5,1,0,0,4,7,0,3,0,0,2] [] [] t20128 = true := by
  decide +kernel
def t20127 : CertTree := (.dual 10001 [(556,p 0x2eb9694174c8314398834518828c2),(555,p 0x2eb96941344731439882c518820c2),(556,p 0x5c94a4318c)] [])
theorem t20127_ok : checkTreeNode 12 85 8 [5,1,0,7,4,0,0,3,0,0,2] [] [] t20127 = true := by
  decide +kernel
def t20126 : CertTree := (.dual 10000 [(1111,p 0x2eb96941344831468a41852082902),(556,p 0x174c94a089a318a),(1111,p 0x1725291e318c)] [])
theorem t20126_ok : checkTreeNode 12 85 8 [5,1,7,0,4,0,0,3,0,0,2] [] [] t20126 = true := by
  decide +kernel
def t20125 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t20125_ok : checkTreeNode 12 85 8 [5,1,0,0,4,0,0,3,0,0,2] [7] [] t20125 = true := by
  decide +kernel
def t20096 : CertTree := (.branch false t40908 [(2,t40909),(3,t40910),(4,t40911),(5,t40912),(7,t40913)])
theorem t20096_ok : checkTreeNode 12 85 8 [5,1,0,0,0,0,3,0,4,7,2] [] [] t20096 = true := by
  dsimp only [t20096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40908_ok,t40909_ok,t40910_ok,t40911_ok,t40912_ok,t40913_ok]
  decide +kernel
def t20095 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f34518828c2),(1,p 0x172d4916a4113cd2c418820c2),(2,p 0x172d4916a4113cd24418820c2),(3,p 0xb96a48f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t20095_ok : checkTreeNode 12 85 8 [5,1,0,0,0,0,3,7,4,0,2] [] [] t20095 = true := by
  decide +kernel
def t20094 : CertTree := (.branch false t40902 [(2,t40903),(3,t40904),(4,t40905),(7,t40906),(9,t40907)])
theorem t20094_ok : checkTreeNode 12 85 8 [5,1,0,0,0,7,3,0,4,0,2] [] [] t20094 = true := by
  dsimp only [t20094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40902_ok,t40903_ok,t40904_ok,t40905_ok,t40906_ok,t40907_ok]
  decide +kernel
def t20093 : CertTree := (.branch false t40896 [(2,t40897),(3,t40898),(5,t40899),(7,t40900),(9,t40901)])
theorem t20093_ok : checkTreeNode 12 85 8 [5,1,0,0,7,0,3,0,4,0,2] [] [] t20093 = true := by
  dsimp only [t20093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40896_ok,t40897_ok,t40898_ok,t40899_ok,t40900_ok,t40901_ok]
  decide +kernel
def t20092 : CertTree := (.branch false t40890 [(2,t40891),(4,t40892),(5,t40893),(7,t40894),(9,t40895)])
theorem t20092_ok : checkTreeNode 12 85 8 [5,1,0,7,0,0,3,0,4,0,2] [] [] t20092 = true := by
  dsimp only [t20092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40890_ok,t40891_ok,t40892_ok,t40893_ok,t40894_ok,t40895_ok]
  decide +kernel
def t20091 : CertTree := (.dual 16 [(1,p 0x2e5a924c941c89e58841842082102),(2,p 0x2e5a924c941c79e58841842082102),(1,p 0x2e5a924c841c79a2108),(2,p 0x294a)] [])
theorem t20091_ok : checkTreeNode 12 85 8 [5,1,7,0,0,0,3,0,4,0,2] [] [] t20091 = true := by
  decide +kernel
def t20090 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t20090_ok : checkTreeNode 12 85 8 [5,1,0,0,0,0,3,0,4,0,2] [7] [] t20090 = true := by
  decide +kernel
def t9157 : CertTree := (.branch false t20125 [(2,t20126),(3,t20127),(5,t20128),(6,t20129),(8,t20130),(9,t20131)])
theorem t9157_ok : checkTreeNode 12 85 7 [5,1,0,0,4,0,0,3,0,0,2] [] [] t9157 = true := by
  dsimp only [t9157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20125_ok,t20126_ok,t20127_ok,t20128_ok,t20129_ok,t20130_ok,t20131_ok]
  decide +kernel
def t9148 : CertTree := (.branch false t20090 [(2,t20091),(3,t20092),(4,t20093),(5,t20094),(7,t20095),(9,t20096)])
theorem t9148_ok : checkTreeNode 12 85 7 [5,1,0,0,0,0,3,0,4,0,2] [] [] t9148 = true := by
  dsimp only [t9148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20090_ok,t20091_ok,t20092_ok,t20093_ok,t20094_ok,t20095_ok,t20096_ok]
  decide +kernel
def t3567 : CertTree := (.dual 7 [(1,p 0x2e5a504d120c51a58a3107)] [])
theorem t3567_ok : checkTreeNode 12 85 6 [0,1,0,0,4,0,0,3,0,5,2] [] [] t3567 = true := by
  decide +kernel
def t3566 : CertTree := (.dual 10000 [(333,p 0x5cb5245a905d320c51e68a310b),(667,p 0x5cb5245a904d11cc51a5883109),(667,p 0x2e5a9244f18c5163863107),(333,p 0x16a50f18c6084205)] [])
theorem t3566_ok : checkTreeNode 12 85 6 [0,1,0,0,4,0,0,3,5,0,2] [] [] t3566 = true := by
  decide +kernel
def t3565 : CertTree := (.dual 10001 [(789,p 0x5d72d2816939320c51e68a310b),(220,p 0x5d72d2816939120c51658a3107),(131,p 0x2e4a524483143863107)] [])
theorem t3565_ok : checkTreeNode 12 85 6 [0,1,0,0,4,0,5,3,0,0,2] [] [] t3565 = true := by
  decide +kernel
def t3564 : CertTree := (.dual 7 [(1,p 0x5d72d282641cc20e51a58a3107)] [])
theorem t3564_ok : checkTreeNode 12 85 6 [0,1,0,0,4,5,0,3,0,0,2] [] [] t3564 = true := by
  decide +kernel
def t3563 : CertTree := (.dual 9999 [(333,p 0x5d72d282e990628731068a310b),(667,p 0x5d72d282688e62863105883109),(333,p 0x5d72d282288e62863104883109),(667,p 0xb52878c6305),(3000,p 0x3)] [])
theorem t3563_ok : checkTreeNode 12 85 6 [0,1,0,5,4,0,0,3,0,0,2] [] [] t3563 = true := by
  decide +kernel
def t3562 : CertTree := (.dual 10000 [(345,p 0x5d72d282e890628d18830a410b),(345,p 0x5d72d282a890628d14830a410b),(689,p 0x2eb96941144831468a4187),(690,p 0x14a503),(3448,p 0x3)] [])
theorem t3562_ok : checkTreeNode 12 85 6 [0,1,5,0,4,0,0,3,0,0,2] [] [] t3562 = true := by
  decide +kernel
def t3561 : CertTree := (.advance 0 2 t9157)
theorem t3561_ok : checkTreeNode 12 85 6 [5,1,0,0,4,0,0,3,0,0,2] [] [] t3561 = true := by
  dsimp only [t3561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9157_ok]
  decide +kernel
def t3560 : CertTree := (.dual 48 [(2,p 0xbae5a505d320c51e68a310b),(1,p 0xbae5a504d11cc51a5883109),(2,p 0xbae5a504511cc51a4883109),(3,p 0x2e5a5244f18c5163863107),(1,p 0x16a50f18c6084205),(15,p 0x3)] [])
theorem t3560_ok : checkTreeNode 12 85 6 [0,1,0,0,4,0,0,3,0,0,2] [5] [] t3560 = true := by
  decide +kernel
def t3558 : CertTree := (.dual 9999 [(769,p 0x172d072a79e58a3109),(769,p 0x1121071e6963863107),(770,p 0x1a5963863105)] [])
theorem t3558_ok : checkTreeNode 12 85 6 [0,1,0,0,0,0,3,0,5,4,2] [] [] t3558 = true := by
  decide +kernel
def t3557 : CertTree := (.dual 10003 [(455,p 0x2e5a5029272289a58a3109),(454,p 0x2e5a5025272289a58a3109),(455,p 0x2e5a5025272289a4883109),(454,p 0xc6305),(3637,p 0x3)] [])
theorem t3557_ok : checkTreeNode 12 85 6 [0,1,0,0,0,0,3,5,0,4,2] [] [] t3557 = true := by
  decide +kernel
def t3556 : CertTree := (.dual 10001 [(253,p 0x2eb96838b4189a278e310b),(380,p 0x2eb96838b41889e58a3109),(633,p 0x1744841c7964883107),(253,p 0x2529123863105),(4810,p 0x3)] [])
theorem t3556_ok : checkTreeNode 12 85 6 [0,1,0,0,0,5,3,0,0,4,2] [] [] t3556 = true := by
  decide +kernel
def t3555 : CertTree := (.dual 10000 [(286,p 0x2eb96839320c51e58a310b),(285,p 0x2eb94839120c51e58a310b),(286,p 0x2eb94839120c51e58a3109),(286,p 0x2e890838f1cc5163863107),(571,p 0x2e890838f18c5163863107),(1715,p 0x5)] [])
theorem t3555_ok : checkTreeNode 12 85 6 [0,1,0,0,5,0,3,0,0,4,2] [] [] t3555 = true := by
  decide +kernel
def t3554 : CertTree := (.dual 10000 [(577,p 0x2eb9683933c729058a3109),(385,p 0x2ea9283913c729058a3109),(384,p 0x2e99283913c72904883109),(2308,p 0x5)] [])
theorem t3554_ok : checkTreeNode 12 85 6 [0,1,0,5,0,0,3,0,0,4,2] [] [] t3554 = true := by
  decide +kernel
def t3553 : CertTree := (.conflictDup 1 3 9 11)
theorem t3553_ok : checkTreeNode 12 85 6 [0,1,5,0,0,0,3,0,0,4,2] [] [] t3553 = true := by
  decide +kernel
def t3552 : CertTree := (.conflictDup 0 2 9 11)
theorem t3552_ok : checkTreeNode 12 85 6 [5,1,0,0,0,0,3,0,0,4,2] [] [] t3552 = true := by
  decide +kernel
def t3551 : CertTree := (.dual 48 [(2,p 0x5d72d072689e68a310b),(1,p 0x5d725072279a5883109),(2,p 0x5d721072279a4883109),(3,p 0x5d121071e6963863107),(1,p 0x21081a5884205),(15,p 0x3)] [])
theorem t3551_ok : checkTreeNode 12 85 6 [0,1,0,0,0,0,3,0,0,4,2] [5] [] t3551 = true := by
  decide +kernel
def t3550 : CertTree := (.dual 9999 [(769,p 0x172d072a79e58a3109),(769,p 0x1121071e6963863107),(770,p 0x1a5963863105)] [])
theorem t3550_ok : checkTreeNode 12 85 6 [0,1,0,0,0,0,3,0,4,5,2] [] [] t3550 = true := by
  decide +kernel
def t3549 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d472689e68a310b),(1,p 0x2e5a922d482279a5883109),(2,p 0x2e5a922d482279a4883109),(3,p 0x172d491e6963863107),(1,p 0x2d4a1a5884205),(15,p 0x3)] [])
theorem t3549_ok : checkTreeNode 12 85 6 [0,1,0,0,0,0,3,5,4,0,2] [] [] t3549 = true := by
  decide +kernel
def t3548 : CertTree := (.dual 10003 [(355,p 0x5cb524b96838b4189a278e310d),(97,p 0x5cb524b96838b41889e68c3109),(419,p 0x5cb524b92838941879a4883109),(64,p 0xb96a4884206923863107),(678,p 0x5cb5245923863105)] [])
theorem t3548_ok : checkTreeNode 12 85 6 [0,1,0,0,0,5,3,0,4,0,2] [] [] t3548 = true := by
  decide +kernel
def t3547 : CertTree := (.dual 10003 [(252,p 0x5cb524b96839320c51e68a310b),(503,p 0x5cb524b9683911cc51e58a310b),(31,p 0x5cb524b92838f1cc51e58a310b),(786,p 0x5cb524990838f1cc5163863107),(158,p 0x172d4910840f1cc5163863105)] [])
theorem t3547_ok : checkTreeNode 12 85 6 [0,1,0,0,5,0,3,0,4,0,2] [] [] t3547 = true := by
  decide +kernel
def t3546 : CertTree := (.dual 10002 [(213,p 0x5cb524b9683933c729058a310b),(425,p 0x5cb524b9683913c729058a310b),(213,p 0x5cb524b9683913c729058a3109),(426,p 0x5cb52499283913c72904883109),(425,p 0x2d4a0e6305),(3404,p 0x3)] [])
theorem t3546_ok : checkTreeNode 12 85 6 [0,1,0,5,0,0,3,0,4,0,2] [] [] t3546 = true := by
  decide +kernel
def t3545 : CertTree := (.dual 10003 [(105,p 0x5cb524b9683974cf1c830e410f),(93,p 0x5cb524b9683953cf14830a410b),(513,p 0x5cb524b9683933cf14830a410b),(93,p 0x5cb524b9683933cf1083084109),(24,p 0x5cb52499283933cf1083084109),(652,p 0xb96a49121071e68a4207),(105,p 0x172d491e5884207),(35,p 0x2e5a921cc6084205),(3427,p 0x3)] [])
theorem t3545_ok : checkTreeNode 12 85 6 [0,1,5,0,0,0,3,0,4,0,2] [] [] t3545 = true := by
  decide +kernel
def t3544 : CertTree := (.advance 0 2 t9148)
theorem t3544_ok : checkTreeNode 12 85 6 [5,1,0,0,0,0,3,0,4,0,2] [] [] t3544 = true := by
  dsimp only [t3544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9148_ok]
  decide +kernel
def t3543 : CertTree := (.dual 48 [(2,p 0xb96a4972d072689e68a310b),(1,p 0xb96a49725072279a5883109),(2,p 0xb96a49721072279a4883109),(3,p 0xb96a49121071e6963863107),(1,p 0x5a9421081a5884205),(15,p 0x3)] [])
theorem t3543_ok : checkTreeNode 12 85 6 [0,1,0,0,0,0,3,0,4,0,2] [5] [] t3543 = true := by
  decide +kernel
def t1083 : CertTree := (.branch false t3560 [(0,t3561),(2,t3562),(3,t3563),(5,t3564),(6,t3565),(8,t3566),(9,t3567)])
theorem t1083_ok : checkTreeNode 12 85 5 [0,1,0,0,4,0,0,3,0,0,2] [] [] t1083 = true := by
  dsimp only [t1083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3560_ok,t3561_ok,t3562_ok,t3563_ok,t3564_ok,t3565_ok,t3566_ok,t3567_ok]
  decide +kernel
def t1082 : CertTree := (.dual 10000 [(606,p 0xbae5a505d344829068a310b),(303,p 0xbae5a504d13462905883109),(303,p 0xbae5a504513462904883109),(303,p 0x2d4a0c6305),(455,p 0x16a503)] [])
theorem t1082_ok : checkTreeNode 12 85 5 [0,1,0,4,0,0,0,3,0,0,2] [] [] t1082 = true := by
  decide +kernel
def t1081 : CertTree := (.dual 9998 [(444,p 0xbae5a504d144d18830a4109),(889,p 0xbae5a504d144b1483084109),(111,p 0xbae5a5045134b1483084109),(223,p 0x2d4a1e68a5287),(444,p 0x2d4a0c6303)] [])
theorem t1081_ok : checkTreeNode 12 85 5 [0,1,4,0,0,0,0,3,0,0,2] [] [] t1081 = true := by
  decide +kernel
def t1079 : CertTree := (.dual 48 [(2,p 0x175cb4a0ba689e68a310b),(1,p 0x175cb4a09a279a5883109),(2,p 0x175cb4a08a279a4883109),(3,p 0x5cb4a489e6963863107),(1,p 0xb52879a5884205),(15,p 0x3)] [])
theorem t1079_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,0,3,0,0,2] [4] [] t1079 = true := by
  decide +kernel
def t1078 : CertTree := (.branch false t3551 [(0,t3552),(2,t3553),(3,t3554),(4,t3555),(5,t3556),(7,t3557),(8,t3558)])
theorem t1078_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,3,0,0,4,2] [] [] t1078 = true := by
  dsimp only [t1078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3551_ok,t3552_ok,t3553_ok,t3554_ok,t3555_ok,t3556_ok,t3557_ok,t3558_ok]
  decide +kernel
def t1077 : CertTree := (.branch false t3543 [(0,t3544),(2,t3545),(3,t3546),(4,t3547),(5,t3548),(7,t3549),(9,t3550)])
theorem t1077_ok : checkTreeNode 12 85 5 [0,1,0,0,0,0,3,0,4,0,2] [] [] t1077 = true := by
  dsimp only [t1077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3543_ok,t3544_ok,t3545_ok,t3546_ok,t3547_ok,t3548_ok,t3549_ok,t3550_ok]
  decide +kernel
end Pure12L85
