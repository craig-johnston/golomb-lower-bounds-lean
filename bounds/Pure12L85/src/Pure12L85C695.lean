import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207412 : CertTree := (.conflictDup 4 7 8 10)
theorem t207412_ok : checkTreeNode 12 85 15 [3,1,0,11,9,6,7,5,14,8,2] [] [] t207412 = true := by
  decide +kernel
def t207411 : CertTree := (.conflictDup 0 3 5 8)
theorem t207411_ok : checkTreeNode 12 85 15 [3,1,14,11,9,6,7,5,0,8,2] [] [] t207411 = true := by
  decide +kernel
def t207410 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207410_ok : checkTreeNode 12 85 15 [3,1,0,11,9,6,7,5,0,8,2] [14] [] t207410 = true := by
  decide +kernel
def t207409 : CertTree := (.conflictDup 4 7 8 11)
theorem t207409_ok : checkTreeNode 12 85 15 [3,1,0,9,11,6,7,5,14,8,2] [] [] t207409 = true := by
  decide +kernel
def t207408 : CertTree := (.conflictDup 0 3 5 8)
theorem t207408_ok : checkTreeNode 12 85 15 [3,1,14,9,11,6,7,5,0,8,2] [] [] t207408 = true := by
  decide +kernel
def t207407 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207407_ok : checkTreeNode 12 85 15 [3,1,0,9,11,6,7,5,0,8,2] [14] [] t207407 = true := by
  decide +kernel
def t200114 : CertTree := (.conflictDup 1 4 8 11)
theorem t200114_ok : checkTreeNode 12 85 14 [3,1,11,10,8,6,0,5,13,7,2] [] [] t200114 = true := by
  decide +kernel
def t200113 : CertTree := (.conflictDup 3 5 6 8)
theorem t200113_ok : checkTreeNode 12 85 14 [3,1,11,10,8,6,13,5,0,7,2] [] [] t200113 = true := by
  decide +kernel
def t200112 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t200112_ok : checkTreeNode 12 85 14 [3,1,11,10,8,6,0,5,0,7,2] [13] [] t200112 = true := by
  decide +kernel
def t200111 : CertTree := (.conflictDup 1 4 8 10)
theorem t200111_ok : checkTreeNode 12 85 14 [3,1,11,8,10,6,0,5,13,7,2] [] [] t200111 = true := by
  decide +kernel
def t200110 : CertTree := (.conflictDup 3 5 6 8)
theorem t200110_ok : checkTreeNode 12 85 14 [3,1,11,8,10,6,13,5,0,7,2] [] [] t200110 = true := by
  decide +kernel
def t200109 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t200109_ok : checkTreeNode 12 85 14 [3,1,11,8,10,6,0,5,0,7,2] [13] [] t200109 = true := by
  decide +kernel
def t200108 : CertTree := (.branch false t207410 [(2,t207411),(8,t207412)])
theorem t200108_ok : checkTreeNode 12 85 14 [3,1,0,11,9,6,7,5,0,8,2] [] [] t200108 = true := by
  dsimp only [t200108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207410_ok,t207411_ok,t207412_ok]
  decide +kernel
def t200107 : CertTree := (.branch false t207407 [(2,t207408),(8,t207409)])
theorem t200107_ok : checkTreeNode 12 85 14 [3,1,0,9,11,6,7,5,0,8,2] [] [] t200107 = true := by
  dsimp only [t200107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207407_ok,t207408_ok,t207409_ok]
  decide +kernel
def t183173 : CertTree := (.conflictDup 3 5 8 11)
theorem t183173_ok : checkTreeNode 12 85 13 [3,1,0,11,10,6,8,5,12,7,2] [] [] t183173 = true := by
  decide +kernel
def t183172 : CertTree := (.conflictDup 1 3 6 8)
theorem t183172_ok : checkTreeNode 12 85 13 [3,1,12,11,10,6,8,5,0,7,2] [] [] t183172 = true := by
  decide +kernel
def t183171 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183171_ok : checkTreeNode 12 85 13 [3,1,0,11,10,6,8,5,0,7,2] [12] [] t183171 = true := by
  decide +kernel
def t183170 : CertTree := (.conflictDup 3 5 8 11)
theorem t183170_ok : checkTreeNode 12 85 13 [3,1,0,10,11,6,8,5,12,7,2] [] [] t183170 = true := by
  decide +kernel
def t183169 : CertTree := (.conflictDup 1 3 6 8)
theorem t183169_ok : checkTreeNode 12 85 13 [3,1,12,10,11,6,8,5,0,7,2] [] [] t183169 = true := by
  decide +kernel
def t183168 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183168_ok : checkTreeNode 12 85 13 [3,1,0,10,11,6,8,5,0,7,2] [12] [] t183168 = true := by
  decide +kernel
def t183167 : CertTree := (.conflictDup 5 8 8 11)
theorem t183167_ok : checkTreeNode 12 85 13 [3,1,0,11,8,6,10,5,12,7,2] [] [] t183167 = true := by
  decide +kernel
def t183166 : CertTree := (.conflictDup 0 3 5 7)
theorem t183166_ok : checkTreeNode 12 85 13 [3,1,12,11,8,6,10,5,0,7,2] [] [] t183166 = true := by
  decide +kernel
def t183165 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183165_ok : checkTreeNode 12 85 13 [3,1,0,11,8,6,10,5,0,7,2] [12] [] t183165 = true := by
  decide +kernel
def t183164 : CertTree := (.conflictDup 3 6 7 10)
theorem t183164_ok : checkTreeNode 12 85 13 [3,1,0,10,8,6,11,5,12,7,2] [] [] t183164 = true := by
  decide +kernel
def t183163 : CertTree := (.conflictDup 0 3 6 8)
theorem t183163_ok : checkTreeNode 12 85 13 [3,1,12,10,8,6,11,5,0,7,2] [] [] t183163 = true := by
  decide +kernel
def t183162 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183162_ok : checkTreeNode 12 85 13 [3,1,0,10,8,6,11,5,0,7,2] [12] [] t183162 = true := by
  decide +kernel
def t183161 : CertTree := (.branch false t200112 [(6,t200113),(8,t200114)])
theorem t183161_ok : checkTreeNode 12 85 13 [3,1,11,10,8,6,0,5,0,7,2] [] [] t183161 = true := by
  dsimp only [t183161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200112_ok,t200113_ok,t200114_ok]
  decide +kernel
def t183160 : CertTree := (.conflictDup 5 8 8 11)
theorem t183160_ok : checkTreeNode 12 85 13 [3,1,0,8,11,6,10,5,12,7,2] [] [] t183160 = true := by
  decide +kernel
def t183159 : CertTree := (.conflictDup 1 4 5 8)
theorem t183159_ok : checkTreeNode 12 85 13 [3,1,12,8,11,6,10,5,0,7,2] [] [] t183159 = true := by
  decide +kernel
def t183158 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183158_ok : checkTreeNode 12 85 13 [3,1,0,8,11,6,10,5,0,7,2] [12] [] t183158 = true := by
  decide +kernel
def t183157 : CertTree := (.branch false t200109 [(6,t200110),(8,t200111)])
theorem t183157_ok : checkTreeNode 12 85 13 [3,1,11,8,10,6,0,5,0,7,2] [] [] t183157 = true := by
  dsimp only [t183157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200109_ok,t200110_ok,t200111_ok]
  decide +kernel
def t183156 : CertTree := (.conflictDup 1 4 8 10)
theorem t183156_ok : checkTreeNode 12 85 13 [3,1,10,8,0,6,0,5,12,7,2] [] [] t183156 = true := by
  decide +kernel
def t183155 : CertTree := (.conflictDup 2 4 5 7)
theorem t183155_ok : checkTreeNode 12 85 13 [3,1,10,8,0,6,12,5,0,7,2] [] [] t183155 = true := by
  decide +kernel
def t183154 : CertTree := (.conflictDup 2 4 4 6)
theorem t183154_ok : checkTreeNode 12 85 13 [3,1,10,8,12,6,0,5,0,7,2] [] [] t183154 = true := by
  decide +kernel
def t183153 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t183153_ok : checkTreeNode 12 85 13 [3,1,10,8,0,6,0,5,0,7,2] [12] [] t183153 = true := by
  decide +kernel
def t183152 : CertTree := (.advance 5 7 t200108)
theorem t183152_ok : checkTreeNode 12 85 13 [3,1,0,11,9,6,7,5,0,8,2] [] [] t183152 = true := by
  dsimp only [t183152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200108_ok]
  decide +kernel
def t183151 : CertTree := (.advance 5 7 t200107)
theorem t183151_ok : checkTreeNode 12 85 13 [3,1,0,9,11,6,7,5,0,8,2] [] [] t183151 = true := by
  dsimp only [t183151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200107_ok]
  decide +kernel
def t183150 : CertTree := (.conflictDup 4 7 8 11)
theorem t183150_ok : checkTreeNode 12 85 13 [3,1,0,11,7,6,9,5,12,8,2] [] [] t183150 = true := by
  decide +kernel
def t183149 : CertTree := (.conflictDup 0 4 4 8)
theorem t183149_ok : checkTreeNode 12 85 13 [3,1,12,11,7,6,9,5,0,8,2] [] [] t183149 = true := by
  decide +kernel
def t183148 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183148_ok : checkTreeNode 12 85 13 [3,1,0,11,7,6,9,5,0,8,2] [12] [] t183148 = true := by
  decide +kernel
def t183147 : CertTree := (.conflictDup 5 8 8 10)
theorem t183147_ok : checkTreeNode 12 85 13 [3,1,0,7,11,6,9,5,12,8,2] [] [] t183147 = true := by
  decide +kernel
def t183146 : CertTree := (.conflictDup 1 4 5 8)
theorem t183146_ok : checkTreeNode 12 85 13 [3,1,12,7,11,6,9,5,0,8,2] [] [] t183146 = true := by
  decide +kernel
def t183145 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t183145_ok : checkTreeNode 12 85 13 [3,1,0,7,11,6,9,5,0,8,2] [12] [] t183145 = true := by
  decide +kernel
def t153167 : CertTree := (.conflictDup 4 6 7 9)
theorem t153167_ok : checkTreeNode 12 85 12 [3,1,0,0,10,6,8,5,11,7,2] [] [] t153167 = true := by
  decide +kernel
def t153166 : CertTree := (.branch false t183171 [(2,t183172),(8,t183173)])
theorem t153166_ok : checkTreeNode 12 85 12 [3,1,0,11,10,6,8,5,0,7,2] [] [] t153166 = true := by
  dsimp only [t153166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183171_ok,t183172_ok,t183173_ok]
  decide +kernel
def t153165 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t153165_ok : checkTreeNode 12 85 12 [3,1,11,0,10,6,8,5,0,7,2] [] [] t153165 = true := by
  decide +kernel
def t153164 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t153164_ok : checkTreeNode 12 85 12 [3,1,0,0,10,6,8,5,0,7,2] [11] [] t153164 = true := by
  decide +kernel
def t153163 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t153163_ok : checkTreeNode 12 85 12 [3,1,0,10,0,6,8,5,11,7,2] [] [] t153163 = true := by
  decide +kernel
def t153162 : CertTree := (.branch false t183168 [(2,t183169),(8,t183170)])
theorem t153162_ok : checkTreeNode 12 85 12 [3,1,0,10,11,6,8,5,0,7,2] [] [] t153162 = true := by
  dsimp only [t153162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183168_ok,t183169_ok,t183170_ok]
  decide +kernel
def t153161 : CertTree := (.dual 1 [(1,p 0x94a4294a)] [])
theorem t153161_ok : checkTreeNode 12 85 12 [3,1,11,10,0,6,8,5,0,7,2] [] [] t153161 = true := by
  decide +kernel
def t153160 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t153160_ok : checkTreeNode 12 85 12 [3,1,0,10,0,6,8,5,0,7,2] [11] [] t153160 = true := by
  decide +kernel
def t153159 : CertTree := (.conflictDup 5 7 8 10)
theorem t153159_ok : checkTreeNode 12 85 12 [3,1,0,0,8,6,11,5,10,7,2] [] [] t153159 = true := by
  decide +kernel
def t153158 : CertTree := (.conflictDup 3 5 8 11)
theorem t153158_ok : checkTreeNode 12 85 12 [3,1,0,11,8,6,0,5,10,7,2] [] [] t153158 = true := by
  decide +kernel
def t153157 : CertTree := (.conflictDup 0 3 7 9)
theorem t153157_ok : checkTreeNode 12 85 12 [3,1,11,0,8,6,0,5,10,7,2] [] [] t153157 = true := by
  decide +kernel
def t153156 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t153156_ok : checkTreeNode 12 85 12 [3,1,0,0,8,6,0,5,10,7,2] [11] [] t153156 = true := by
  decide +kernel
def t153155 : CertTree := (.conflictDup 5 7 7 9)
theorem t153155_ok : checkTreeNode 12 85 12 [3,1,0,0,8,6,10,5,11,7,2] [] [] t153155 = true := by
  decide +kernel
def t153154 : CertTree := (.branch false t183165 [(2,t183166),(8,t183167)])
theorem t153154_ok : checkTreeNode 12 85 12 [3,1,0,11,8,6,10,5,0,7,2] [] [] t153154 = true := by
  dsimp only [t153154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183165_ok,t183166_ok,t183167_ok]
  decide +kernel
def t153153 : CertTree := (.conflictDup 0 3 6 8)
theorem t153153_ok : checkTreeNode 12 85 12 [3,1,11,0,8,6,10,5,0,7,2] [] [] t153153 = true := by
  decide +kernel
def t153152 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t153152_ok : checkTreeNode 12 85 12 [3,1,0,0,8,6,10,5,0,7,2] [11] [] t153152 = true := by
  decide +kernel
def t153151 : CertTree := (.conflictDup 3 5 8 10)
theorem t153151_ok : checkTreeNode 12 85 12 [3,1,0,10,8,6,0,5,11,7,2] [] [] t153151 = true := by
  decide +kernel
def t153150 : CertTree := (.branch false t183162 [(2,t183163),(8,t183164)])
theorem t153150_ok : checkTreeNode 12 85 12 [3,1,0,10,8,6,11,5,0,7,2] [] [] t153150 = true := by
  dsimp only [t153150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183162_ok,t183163_ok,t183164_ok]
  decide +kernel
def t153149 : CertTree := (.advance 1 3 t183161)
theorem t153149_ok : checkTreeNode 12 85 12 [3,1,11,10,8,6,0,5,0,7,2] [] [] t153149 = true := by
  dsimp only [t153149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183161_ok]
  decide +kernel
def t153148 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153148_ok : checkTreeNode 12 85 12 [3,1,0,10,8,6,0,5,0,7,2] [11] [] t153148 = true := by
  decide +kernel
def t153147 : CertTree := (.conflictDup 5 7 8 10)
theorem t153147_ok : checkTreeNode 12 85 12 [3,1,0,8,0,6,11,5,10,7,2] [] [] t153147 = true := by
  decide +kernel
def t153146 : CertTree := (.conflictDup 3 5 8 11)
theorem t153146_ok : checkTreeNode 12 85 12 [3,1,0,8,11,6,0,5,10,7,2] [] [] t153146 = true := by
  decide +kernel
def t153145 : CertTree := (.conflictDup 2 4 8 11)
theorem t153145_ok : checkTreeNode 12 85 12 [3,1,11,8,0,6,0,5,10,7,2] [] [] t153145 = true := by
  decide +kernel
def t153144 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t153144_ok : checkTreeNode 12 85 12 [3,1,0,8,0,6,0,5,10,7,2] [11] [] t153144 = true := by
  decide +kernel
def t153143 : CertTree := (.conflictDup 5 7 7 9)
theorem t153143_ok : checkTreeNode 12 85 12 [3,1,0,8,0,6,10,5,11,7,2] [] [] t153143 = true := by
  decide +kernel
def t153142 : CertTree := (.branch false t183158 [(2,t183159),(8,t183160)])
theorem t153142_ok : checkTreeNode 12 85 12 [3,1,0,8,11,6,10,5,0,7,2] [] [] t153142 = true := by
  dsimp only [t153142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183158_ok,t183159_ok,t183160_ok]
  decide +kernel
def t153141 : CertTree := (.conflictDup 0 3 6 8)
theorem t153141_ok : checkTreeNode 12 85 12 [3,1,11,8,0,6,10,5,0,7,2] [] [] t153141 = true := by
  decide +kernel
def t153140 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t153140_ok : checkTreeNode 12 85 12 [3,1,0,8,0,6,10,5,0,7,2] [11] [] t153140 = true := by
  decide +kernel
def t153139 : CertTree := (.conflictDup 3 5 8 10)
theorem t153139_ok : checkTreeNode 12 85 12 [3,1,0,8,10,6,0,5,11,7,2] [] [] t153139 = true := by
  decide +kernel
def t153138 : CertTree := (.conflictDup 4 6 6 8)
theorem t153138_ok : checkTreeNode 12 85 12 [3,1,0,8,10,6,11,5,0,7,2] [] [] t153138 = true := by
  decide +kernel
def t153137 : CertTree := (.advance 1 3 t183157)
theorem t153137_ok : checkTreeNode 12 85 12 [3,1,11,8,10,6,0,5,0,7,2] [] [] t153137 = true := by
  dsimp only [t153137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183157_ok]
  decide +kernel
def t153136 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153136_ok : checkTreeNode 12 85 12 [3,1,0,8,10,6,0,5,0,7,2] [11] [] t153136 = true := by
  decide +kernel
def t153135 : CertTree := (.branch false t183153 [(4,t183154),(6,t183155),(8,t183156)])
theorem t153135_ok : checkTreeNode 12 85 12 [3,1,10,8,0,6,0,5,0,7,2] [] [] t153135 = true := by
  dsimp only [t153135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183153_ok,t183154_ok,t183155_ok,t183156_ok]
  decide +kernel
def t153134 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t153134_ok : checkTreeNode 12 85 12 [3,1,0,0,9,6,7,5,11,8,2] [] [] t153134 = true := by
  decide +kernel
def t153133 : CertTree := (.advance 6 8 t183152)
theorem t153133_ok : checkTreeNode 12 85 12 [3,1,0,11,9,6,7,5,0,8,2] [] [] t153133 = true := by
  dsimp only [t153133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183152_ok]
  decide +kernel
def t153132 : CertTree := (.conflictDup 1 3 6 8)
theorem t153132_ok : checkTreeNode 12 85 12 [3,1,11,0,9,6,7,5,0,8,2] [] [] t153132 = true := by
  decide +kernel
def t153131 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t153131_ok : checkTreeNode 12 85 12 [3,1,0,0,9,6,7,5,0,8,2] [11] [] t153131 = true := by
  decide +kernel
def t153130 : CertTree := (.dual 10000 [(526,p 0x2239482c418820c2),(1053,p 0x1e294824418820c2)] [])
theorem t153130_ok : checkTreeNode 12 85 12 [3,1,0,9,0,6,7,5,11,8,2] [] [] t153130 = true := by
  decide +kernel
def t153129 : CertTree := (.advance 6 8 t183151)
theorem t153129_ok : checkTreeNode 12 85 12 [3,1,0,9,11,6,7,5,0,8,2] [] [] t153129 = true := by
  dsimp only [t153129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183151_ok]
  decide +kernel
def t153128 : CertTree := (.conflictDup 1 3 6 8)
theorem t153128_ok : checkTreeNode 12 85 12 [3,1,11,9,0,6,7,5,0,8,2] [] [] t153128 = true := by
  decide +kernel
def t153127 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t153127_ok : checkTreeNode 12 85 12 [3,1,0,9,0,6,7,5,0,8,2] [11] [] t153127 = true := by
  decide +kernel
def t153126 : CertTree := (.conflictDup 5 7 8 10)
theorem t153126_ok : checkTreeNode 12 85 12 [3,1,0,0,7,6,11,5,9,8,2] [] [] t153126 = true := by
  decide +kernel
def t153125 : CertTree := (.conflictDup 3 6 7 11)
theorem t153125_ok : checkTreeNode 12 85 12 [3,1,0,11,7,6,0,5,9,8,2] [] [] t153125 = true := by
  decide +kernel
def t153124 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t153124_ok : checkTreeNode 12 85 12 [3,1,11,0,7,6,0,5,9,8,2] [] [] t153124 = true := by
  decide +kernel
def t153123 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t153123_ok : checkTreeNode 12 85 12 [3,1,0,0,7,6,0,5,9,8,2] [11] [] t153123 = true := by
  decide +kernel
def t153122 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t153122_ok : checkTreeNode 12 85 12 [3,1,0,0,7,6,9,5,11,8,2] [] [] t153122 = true := by
  decide +kernel
def t153121 : CertTree := (.branch false t183148 [(2,t183149),(8,t183150)])
theorem t153121_ok : checkTreeNode 12 85 12 [3,1,0,11,7,6,9,5,0,8,2] [] [] t153121 = true := by
  dsimp only [t153121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183148_ok,t183149_ok,t183150_ok]
  decide +kernel
def t153120 : CertTree := (.conflictDup 0 3 5 7)
theorem t153120_ok : checkTreeNode 12 85 12 [3,1,11,0,7,6,9,5,0,8,2] [] [] t153120 = true := by
  decide +kernel
def t153119 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t153119_ok : checkTreeNode 12 85 12 [3,1,0,0,7,6,9,5,0,8,2] [11] [] t153119 = true := by
  decide +kernel
def t153118 : CertTree := (.conflictDup 3 5 7 9)
theorem t153118_ok : checkTreeNode 12 85 12 [3,1,0,9,7,6,0,5,11,8,2] [] [] t153118 = true := by
  decide +kernel
def t153117 : CertTree := (.conflictDup 3 5 6 8)
theorem t153117_ok : checkTreeNode 12 85 12 [3,1,0,9,7,6,11,5,0,8,2] [] [] t153117 = true := by
  decide +kernel
def t153116 : CertTree := (.dual 10000 [(741,p 0x5cb4a0890730839439c8),(740,p 0x2e5a5044839839ca),(371,p 0x5a523c739839ca)] [])
theorem t153116_ok : checkTreeNode 12 85 12 [3,1,11,9,7,6,0,5,0,8,2] [] [] t153116 = true := by
  decide +kernel
def t153115 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153115_ok : checkTreeNode 12 85 12 [3,1,0,9,7,6,0,5,0,8,2] [11] [] t153115 = true := by
  decide +kernel
def t153114 : CertTree := (.conflictDup 5 7 8 10)
theorem t153114_ok : checkTreeNode 12 85 12 [3,1,0,7,0,6,11,5,9,8,2] [] [] t153114 = true := by
  decide +kernel
def t153113 : CertTree := (.conflictDup 4 6 8 10)
theorem t153113_ok : checkTreeNode 12 85 12 [3,1,0,7,11,6,0,5,9,8,2] [] [] t153113 = true := by
  decide +kernel
def t153112 : CertTree := (.conflictDup 1 4 8 11)
theorem t153112_ok : checkTreeNode 12 85 12 [3,1,11,7,0,6,0,5,9,8,2] [] [] t153112 = true := by
  decide +kernel
def t153111 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t153111_ok : checkTreeNode 12 85 12 [3,1,0,7,0,6,0,5,9,8,2] [11] [] t153111 = true := by
  decide +kernel
def t153110 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t153110_ok : checkTreeNode 12 85 12 [3,1,0,7,0,6,9,5,11,8,2] [] [] t153110 = true := by
  decide +kernel
def t153109 : CertTree := (.branch false t183145 [(2,t183146),(8,t183147)])
theorem t153109_ok : checkTreeNode 12 85 12 [3,1,0,7,11,6,9,5,0,8,2] [] [] t153109 = true := by
  dsimp only [t153109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183145_ok,t183146_ok,t183147_ok]
  decide +kernel
def t153108 : CertTree := (.conflictDup 0 3 5 7)
theorem t153108_ok : checkTreeNode 12 85 12 [3,1,11,7,0,6,9,5,0,8,2] [] [] t153108 = true := by
  decide +kernel
def t153107 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t153107_ok : checkTreeNode 12 85 12 [3,1,0,7,0,6,9,5,0,8,2] [11] [] t153107 = true := by
  decide +kernel
def t153106 : CertTree := (.conflictDup 3 5 7 9)
theorem t153106_ok : checkTreeNode 12 85 12 [3,1,0,7,9,6,0,5,11,8,2] [] [] t153106 = true := by
  decide +kernel
def t153105 : CertTree := (.conflictDup 3 5 6 8)
theorem t153105_ok : checkTreeNode 12 85 12 [3,1,0,7,9,6,11,5,0,8,2] [] [] t153105 = true := by
  decide +kernel
def t153104 : CertTree := (.conflictDup 0 3 4 6)
theorem t153104_ok : checkTreeNode 12 85 12 [3,1,11,7,9,6,0,5,0,8,2] [] [] t153104 = true := by
  decide +kernel
def t153103 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153103_ok : checkTreeNode 12 85 12 [3,1,0,7,9,6,0,5,0,8,2] [11] [] t153103 = true := by
  decide +kernel
def t153102 : CertTree := (.conflictDup 3 5 6 8)
theorem t153102_ok : checkTreeNode 12 85 12 [3,1,0,7,9,6,11,5,8,10,2] [] [] t153102 = true := by
  decide +kernel
def t153101 : CertTree := (.conflictDup 1 3 9 11)
theorem t153101_ok : checkTreeNode 12 85 12 [3,1,11,7,9,6,0,5,8,10,2] [] [] t153101 = true := by
  decide +kernel
def t153100 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t153100_ok : checkTreeNode 12 85 12 [3,1,0,7,9,6,0,5,8,10,2] [11] [] t153100 = true := by
  decide +kernel
def t113497 : CertTree := (.conflictDup 5 8 8 11)
theorem t113497_ok : checkTreeNode 12 85 11 [3,1,0,0,0,6,8,5,10,7,2] [] [] t113497 = true := by
  decide +kernel
def t113496 : CertTree := (.branch false t153164 [(2,t153165),(3,t153166),(8,t153167)])
theorem t113496_ok : checkTreeNode 12 85 11 [3,1,0,0,10,6,8,5,0,7,2] [] [] t113496 = true := by
  dsimp only [t113496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153164_ok,t153165_ok,t153166_ok,t153167_ok]
  decide +kernel
def t113495 : CertTree := (.branch false t153160 [(2,t153161),(4,t153162),(8,t153163)])
theorem t113495_ok : checkTreeNode 12 85 11 [3,1,0,10,0,6,8,5,0,7,2] [] [] t113495 = true := by
  dsimp only [t113495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153160_ok,t153161_ok,t153162_ok,t153163_ok]
  decide +kernel
def t113494 : CertTree := (.conflictDup 0 3 5 7)
theorem t113494_ok : checkTreeNode 12 85 11 [3,1,10,0,0,6,8,5,0,7,2] [] [] t113494 = true := by
  decide +kernel
def t113493 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t113493_ok : checkTreeNode 12 85 11 [3,1,0,0,0,6,8,5,0,7,2] [10] [] t113493 = true := by
  decide +kernel
def t113492 : CertTree := (.branch false t153156 [(2,t153157),(3,t153158),(6,t153159)])
theorem t113492_ok : checkTreeNode 12 85 11 [3,1,0,0,8,6,0,5,10,7,2] [] [] t113492 = true := by
  dsimp only [t113492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153156_ok,t153157_ok,t153158_ok,t153159_ok]
  decide +kernel
def t113491 : CertTree := (.branch false t153152 [(2,t153153),(3,t153154),(8,t153155)])
theorem t113491_ok : checkTreeNode 12 85 11 [3,1,0,0,8,6,10,5,0,7,2] [] [] t113491 = true := by
  dsimp only [t113491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153152_ok,t153153_ok,t153154_ok,t153155_ok]
  decide +kernel
def t113490 : CertTree := (.branch false t153148 [(2,t153149),(6,t153150),(8,t153151)])
theorem t113490_ok : checkTreeNode 12 85 11 [3,1,0,10,8,6,0,5,0,7,2] [] [] t113490 = true := by
  dsimp only [t113490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153148_ok,t153149_ok,t153150_ok,t153151_ok]
  decide +kernel
def t113489 : CertTree := (.conflictDup 0 3 4 6)
theorem t113489_ok : checkTreeNode 12 85 11 [3,1,10,0,8,6,0,5,0,7,2] [] [] t113489 = true := by
  decide +kernel
def t113488 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t113488_ok : checkTreeNode 12 85 11 [3,1,0,0,8,6,0,5,0,7,2] [10] [] t113488 = true := by
  decide +kernel
def t113487 : CertTree := (.branch false t153144 [(2,t153145),(4,t153146),(6,t153147)])
theorem t113487_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,0,5,10,7,2] [] [] t113487 = true := by
  dsimp only [t113487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153144_ok,t153145_ok,t153146_ok,t153147_ok]
  decide +kernel
def t113486 : CertTree := (.branch false t153140 [(2,t153141),(4,t153142),(8,t153143)])
theorem t113486_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,10,5,0,7,2] [] [] t113486 = true := by
  dsimp only [t113486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153140_ok,t153141_ok,t153142_ok,t153143_ok]
  decide +kernel
def t113485 : CertTree := (.branch false t153136 [(2,t153137),(6,t153138),(8,t153139)])
theorem t113485_ok : checkTreeNode 12 85 11 [3,1,0,8,10,6,0,5,0,7,2] [] [] t113485 = true := by
  dsimp only [t113485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153136_ok,t153137_ok,t153138_ok,t153139_ok]
  decide +kernel
def t113484 : CertTree := (.advance 1 3 t153135)
theorem t113484_ok : checkTreeNode 12 85 11 [3,1,10,8,0,6,0,5,0,7,2] [] [] t113484 = true := by
  dsimp only [t113484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153135_ok]
  decide +kernel
def t113483 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t113483_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,0,5,0,7,2] [10] [] t113483 = true := by
  decide +kernel
def t113482 : CertTree := (.conflictDup 5 7 8 10)
theorem t113482_ok : checkTreeNode 12 85 11 [3,1,0,0,8,6,10,5,7,9,2] [] [] t113482 = true := by
  decide +kernel
def t113481 : CertTree := (.conflictDup 3 5 8 11)
theorem t113481_ok : checkTreeNode 12 85 11 [3,1,0,10,8,6,0,5,7,9,2] [] [] t113481 = true := by
  decide +kernel
def t113480 : CertTree := (.conflictDup 1 3 9 11)
theorem t113480_ok : checkTreeNode 12 85 11 [3,1,10,0,8,6,0,5,7,9,2] [] [] t113480 = true := by
  decide +kernel
def t113479 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t113479_ok : checkTreeNode 12 85 11 [3,1,0,0,8,6,0,5,7,9,2] [10] [] t113479 = true := by
  decide +kernel
def t113478 : CertTree := (.conflictDup 7 9 9 11)
theorem t113478_ok : checkTreeNode 12 85 11 [3,1,0,9,8,6,0,5,7,10,2] [] [] t113478 = true := by
  decide +kernel
def t113477 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t113477_ok : checkTreeNode 12 85 11 [3,1,0,9,8,6,10,5,7,0,2] [] [] t113477 = true := by
  decide +kernel
def t113476 : CertTree := (.conflictDup 0 3 4 6)
theorem t113476_ok : checkTreeNode 12 85 11 [3,1,10,9,8,6,0,5,7,0,2] [] [] t113476 = true := by
  decide +kernel
def t113475 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t113475_ok : checkTreeNode 12 85 11 [3,1,0,9,8,6,0,5,7,0,2] [10] [] t113475 = true := by
  decide +kernel
def t113474 : CertTree := (.conflictDup 5 7 8 10)
theorem t113474_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,10,5,7,9,2] [] [] t113474 = true := by
  decide +kernel
def t113473 : CertTree := (.conflictDup 3 5 8 11)
theorem t113473_ok : checkTreeNode 12 85 11 [3,1,0,8,10,6,0,5,7,9,2] [] [] t113473 = true := by
  decide +kernel
def t113472 : CertTree := (.conflictDup 1 3 9 11)
theorem t113472_ok : checkTreeNode 12 85 11 [3,1,10,8,0,6,0,5,7,9,2] [] [] t113472 = true := by
  decide +kernel
def t113471 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t113471_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,0,5,7,9,2] [10] [] t113471 = true := by
  decide +kernel
def t113470 : CertTree := (.conflictDup 7 9 9 11)
theorem t113470_ok : checkTreeNode 12 85 11 [3,1,0,8,9,6,0,5,7,10,2] [] [] t113470 = true := by
  decide +kernel
def t113469 : CertTree := (.conflictDup 4 6 6 8)
theorem t113469_ok : checkTreeNode 12 85 11 [3,1,0,8,9,6,10,5,7,0,2] [] [] t113469 = true := by
  decide +kernel
def t113468 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t113468_ok : checkTreeNode 12 85 11 [3,1,10,8,9,6,0,5,7,0,2] [] [] t113468 = true := by
  decide +kernel
def t113467 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t113467_ok : checkTreeNode 12 85 11 [3,1,0,8,9,6,0,5,7,0,2] [10] [] t113467 = true := by
  decide +kernel
def t113466 : CertTree := (.branch false t153131 [(2,t153132),(3,t153133),(8,t153134)])
theorem t113466_ok : checkTreeNode 12 85 11 [3,1,0,0,9,6,7,5,0,8,2] [] [] t113466 = true := by
  dsimp only [t113466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153131_ok,t153132_ok,t153133_ok,t153134_ok]
  decide +kernel
def t113465 : CertTree := (.branch false t153127 [(2,t153128),(4,t153129),(8,t153130)])
theorem t113465_ok : checkTreeNode 12 85 11 [3,1,0,9,0,6,7,5,0,8,2] [] [] t113465 = true := by
  dsimp only [t113465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153127_ok,t153128_ok,t153129_ok,t153130_ok]
  decide +kernel
def t113464 : CertTree := (.conflictDup 4 7 8 11)
theorem t113464_ok : checkTreeNode 12 85 11 [3,1,0,0,8,6,7,5,10,9,2] [] [] t113464 = true := by
  decide +kernel
def t113463 : CertTree := (.conflictDup 3 5 5 8)
theorem t113463_ok : checkTreeNode 12 85 11 [3,1,0,10,8,6,7,5,0,9,2] [] [] t113463 = true := by
  decide +kernel
def t113462 : CertTree := (.conflictDup 1 3 9 11)
theorem t113462_ok : checkTreeNode 12 85 11 [3,1,10,0,8,6,7,5,0,9,2] [] [] t113462 = true := by
  decide +kernel
def t113461 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t113461_ok : checkTreeNode 12 85 11 [3,1,0,0,8,6,7,5,0,9,2] [10] [] t113461 = true := by
  decide +kernel
def t113460 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t113460_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,7,5,10,9,2] [] [] t113460 = true := by
  decide +kernel
def t113459 : CertTree := (.conflictDup 3 5 5 8)
theorem t113459_ok : checkTreeNode 12 85 11 [3,1,0,8,10,6,7,5,0,9,2] [] [] t113459 = true := by
  decide +kernel
def t113458 : CertTree := (.conflictDup 1 3 9 11)
theorem t113458_ok : checkTreeNode 12 85 11 [3,1,10,8,0,6,7,5,0,9,2] [] [] t113458 = true := by
  decide +kernel
def t113457 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t113457_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,7,5,0,9,2] [10] [] t113457 = true := by
  decide +kernel
def t113456 : CertTree := (.branch false t153123 [(2,t153124),(3,t153125),(6,t153126)])
theorem t113456_ok : checkTreeNode 12 85 11 [3,1,0,0,7,6,0,5,9,8,2] [] [] t113456 = true := by
  dsimp only [t113456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153123_ok,t153124_ok,t153125_ok,t153126_ok]
  decide +kernel
def t113455 : CertTree := (.branch false t153119 [(2,t153120),(3,t153121),(8,t153122)])
theorem t113455_ok : checkTreeNode 12 85 11 [3,1,0,0,7,6,9,5,0,8,2] [] [] t113455 = true := by
  dsimp only [t113455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153119_ok,t153120_ok,t153121_ok,t153122_ok]
  decide +kernel
def t113454 : CertTree := (.branch false t153115 [(2,t153116),(6,t153117),(8,t153118)])
theorem t113454_ok : checkTreeNode 12 85 11 [3,1,0,9,7,6,0,5,0,8,2] [] [] t113454 = true := by
  dsimp only [t113454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153115_ok,t153116_ok,t153117_ok,t153118_ok]
  decide +kernel
def t113453 : CertTree := (.conflictDup 3 6 8 11)
theorem t113453_ok : checkTreeNode 12 85 11 [3,1,0,8,7,6,0,5,10,9,2] [] [] t113453 = true := by
  decide +kernel
def t113452 : CertTree := (.conflictDup 3 5 6 8)
theorem t113452_ok : checkTreeNode 12 85 11 [3,1,0,8,7,6,10,5,0,9,2] [] [] t113452 = true := by
  decide +kernel
def t113451 : CertTree := (.conflictDup 1 3 9 11)
theorem t113451_ok : checkTreeNode 12 85 11 [3,1,10,8,7,6,0,5,0,9,2] [] [] t113451 = true := by
  decide +kernel
def t113450 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t113450_ok : checkTreeNode 12 85 11 [3,1,0,8,7,6,0,5,0,9,2] [10] [] t113450 = true := by
  decide +kernel
def t113449 : CertTree := (.conflictDup 3 6 8 11)
theorem t113449_ok : checkTreeNode 12 85 11 [3,1,0,8,7,6,0,5,9,10,2] [] [] t113449 = true := by
  decide +kernel
def t113448 : CertTree := (.conflictDup 3 5 6 8)
theorem t113448_ok : checkTreeNode 12 85 11 [3,1,0,8,7,6,10,5,9,0,2] [] [] t113448 = true := by
  decide +kernel
def t113447 : CertTree := (.conflictDup 0 3 7 9)
theorem t113447_ok : checkTreeNode 12 85 11 [3,1,10,8,7,6,0,5,9,0,2] [] [] t113447 = true := by
  decide +kernel
def t113446 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t113446_ok : checkTreeNode 12 85 11 [3,1,0,8,7,6,0,5,9,0,2] [10] [] t113446 = true := by
  decide +kernel
def t113445 : CertTree := (.branch false t153111 [(2,t153112),(4,t153113),(6,t153114)])
theorem t113445_ok : checkTreeNode 12 85 11 [3,1,0,7,0,6,0,5,9,8,2] [] [] t113445 = true := by
  dsimp only [t113445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153111_ok,t153112_ok,t153113_ok,t153114_ok]
  decide +kernel
def t113444 : CertTree := (.branch false t153107 [(2,t153108),(4,t153109),(8,t153110)])
theorem t113444_ok : checkTreeNode 12 85 11 [3,1,0,7,0,6,9,5,0,8,2] [] [] t113444 = true := by
  dsimp only [t113444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153107_ok,t153108_ok,t153109_ok,t153110_ok]
  decide +kernel
def t113443 : CertTree := (.branch false t153103 [(2,t153104),(6,t153105),(8,t153106)])
theorem t113443_ok : checkTreeNode 12 85 11 [3,1,0,7,9,6,0,5,0,8,2] [] [] t113443 = true := by
  dsimp only [t113443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153103_ok,t153104_ok,t153105_ok,t153106_ok]
  decide +kernel
def t113442 : CertTree := (.dual 10002 [(833,p 0x1e314824418820c2),(834,p 0x1a314824418820c2),(2500,p 0x294a)] [])
theorem t113442_ok : checkTreeNode 12 85 11 [3,1,0,7,0,6,10,5,8,9,2] [] [] t113442 = true := by
  decide +kernel
def t113441 : CertTree := (.conflictDup 3 5 8 10)
theorem t113441_ok : checkTreeNode 12 85 11 [3,1,0,7,10,6,0,5,8,9,2] [] [] t113441 = true := by
  decide +kernel
def t113440 : CertTree := (.conflictDup 1 3 9 11)
theorem t113440_ok : checkTreeNode 12 85 11 [3,1,10,7,0,6,0,5,8,9,2] [] [] t113440 = true := by
  decide +kernel
def t113439 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t113439_ok : checkTreeNode 12 85 11 [3,1,0,7,0,6,0,5,8,9,2] [10] [] t113439 = true := by
  decide +kernel
def t113438 : CertTree := (.branch false t153100 [(2,t153101),(6,t153102)])
theorem t113438_ok : checkTreeNode 12 85 11 [3,1,0,7,9,6,0,5,8,10,2] [] [] t113438 = true := by
  dsimp only [t113438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153100_ok,t153101_ok,t153102_ok]
  decide +kernel
def t113437 : CertTree := (.conflictDup 4 6 6 8)
theorem t113437_ok : checkTreeNode 12 85 11 [3,1,0,7,9,6,10,5,8,0,2] [] [] t113437 = true := by
  decide +kernel
def t113436 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t113436_ok : checkTreeNode 12 85 11 [3,1,10,7,9,6,0,5,8,0,2] [] [] t113436 = true := by
  decide +kernel
def t113435 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t113435_ok : checkTreeNode 12 85 11 [3,1,0,7,9,6,0,5,8,0,2] [10] [] t113435 = true := by
  decide +kernel
def t113434 : CertTree := (.conflictDup 5 8 8 10)
theorem t113434_ok : checkTreeNode 12 85 11 [3,1,0,7,0,6,8,5,10,9,2] [] [] t113434 = true := by
  decide +kernel
def t113433 : CertTree := (.dual 23 [(1,p 0x172d2816938b4984a4a34618830c2),(1,p 0xb96940b49c4a4c34618828c2)] [])
theorem t113433_ok : checkTreeNode 12 85 11 [3,1,0,7,10,6,8,5,0,9,2] [] [] t113433 = true := by
  decide +kernel
def t113432 : CertTree := (.conflictDup 1 3 9 11)
theorem t113432_ok : checkTreeNode 12 85 11 [3,1,10,7,0,6,8,5,0,9,2] [] [] t113432 = true := by
  decide +kernel
def t113431 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t113431_ok : checkTreeNode 12 85 11 [3,1,0,7,0,6,8,5,0,9,2] [10] [] t113431 = true := by
  decide +kernel
def t113430 : CertTree := (.conflictDup 3 6 8 11)
theorem t113430_ok : checkTreeNode 12 85 11 [3,1,0,7,8,6,0,5,10,9,2] [] [] t113430 = true := by
  decide +kernel
def t113429 : CertTree := (.conflictDup 3 5 6 8)
theorem t113429_ok : checkTreeNode 12 85 11 [3,1,0,7,8,6,10,5,0,9,2] [] [] t113429 = true := by
  decide +kernel
def t113428 : CertTree := (.conflictDup 1 3 9 11)
theorem t113428_ok : checkTreeNode 12 85 11 [3,1,10,7,8,6,0,5,0,9,2] [] [] t113428 = true := by
  decide +kernel
def t113427 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t113427_ok : checkTreeNode 12 85 11 [3,1,0,7,8,6,0,5,0,9,2] [10] [] t113427 = true := by
  decide +kernel
def t113426 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t113426_ok : checkTreeNode 12 85 11 [3,1,7,0,0,6,0,5,9,10,2] [] [] t113426 = true := by
  decide +kernel
def t113425 : CertTree := (.dual 8 [(1,p 0x2e5a922d481e68a41842082102),(1,p 0x2d4a162108)] [])
theorem t113425_ok : checkTreeNode 12 85 11 [3,1,7,0,0,6,10,5,9,0,2] [] [] t113425 = true := by
  decide +kernel
def t113424 : CertTree := (.dual 9998 [(833,p 0xb96a48b520992730839468a41852082902),(2500,p 0x16a50739c2108)] [])
theorem t113424_ok : checkTreeNode 12 85 11 [3,1,7,0,10,6,0,5,9,0,2] [] [] t113424 = true := by
  decide +kernel
def t113423 : CertTree := (.dual 10000 [(64,p 0xb96a48b520990730f18a40c51852882942),(1019,p 0x2e5a922d482641cc3c62902946),(63,p 0x172d492641cc3c62902946),(128,p 0xb96a49120e61e2948),(382,p 0xb96a4911ce61a2948),(382,p 0x16a50739c314a),(64,p 0x14a50739c314a),(382,p 0x14a50739c294a)] [])
theorem t113423_ok : checkTreeNode 12 85 11 [3,1,7,10,0,6,0,5,9,0,2] [] [] t113423 = true := by
  decide +kernel
def t113422 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t113422_ok : checkTreeNode 12 85 11 [3,1,7,0,0,6,0,5,9,0,2] [10] [] t113422 = true := by
  decide +kernel
def t74684 : CertTree := (.branch false t113493 [(2,t113494),(3,t113495),(4,t113496),(8,t113497)])
theorem t74684_ok : checkTreeNode 12 85 10 [3,1,0,0,0,6,8,5,0,7,2] [] [] t74684 = true := by
  dsimp only [t74684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113493_ok,t113494_ok,t113495_ok,t113496_ok,t113497_ok]
  decide +kernel
def t74683 : CertTree := (.branch false t113488 [(2,t113489),(3,t113490),(6,t113491),(8,t113492)])
theorem t74683_ok : checkTreeNode 12 85 10 [3,1,0,0,8,6,0,5,0,7,2] [] [] t74683 = true := by
  dsimp only [t74683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113488_ok,t113489_ok,t113490_ok,t113491_ok,t113492_ok]
  decide +kernel
def t74682 : CertTree := (.branch false t113483 [(2,t113484),(4,t113485),(6,t113486),(8,t113487)])
theorem t74682_ok : checkTreeNode 12 85 10 [3,1,0,8,0,6,0,5,0,7,2] [] [] t74682 = true := by
  dsimp only [t74682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113483_ok,t113484_ok,t113485_ok,t113486_ok,t113487_ok]
  decide +kernel
def t74681 : CertTree := (.branch false t113479 [(2,t113480),(3,t113481),(6,t113482)])
theorem t74681_ok : checkTreeNode 12 85 10 [3,1,0,0,8,6,0,5,7,9,2] [] [] t74681 = true := by
  dsimp only [t74681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113479_ok,t113480_ok,t113481_ok,t113482_ok]
  decide +kernel
def t74680 : CertTree := (.conflictDup 4 6 6 8)
theorem t74680_ok : checkTreeNode 12 85 10 [3,1,0,0,8,6,9,5,7,0,2] [] [] t74680 = true := by
  decide +kernel
def t74679 : CertTree := (.branch false t113475 [(2,t113476),(6,t113477),(9,t113478)])
theorem t74679_ok : checkTreeNode 12 85 10 [3,1,0,9,8,6,0,5,7,0,2] [] [] t74679 = true := by
  dsimp only [t74679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113475_ok,t113476_ok,t113477_ok,t113478_ok]
  decide +kernel
def t74678 : CertTree := (.dual 10 [(1,p 0xb96a48b520992730839468a41852082102),(2,p 0x16a50739c2108)] [])
theorem t74678_ok : checkTreeNode 12 85 10 [3,1,9,0,8,6,0,5,7,0,2] [] [] t74678 = true := by
  decide +kernel
def t74677 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t74677_ok : checkTreeNode 12 85 10 [3,1,0,0,8,6,0,5,7,0,2] [9] [] t74677 = true := by
  decide +kernel
def t74676 : CertTree := (.branch false t113471 [(2,t113472),(4,t113473),(6,t113474)])
theorem t74676_ok : checkTreeNode 12 85 10 [3,1,0,8,0,6,0,5,7,9,2] [] [] t74676 = true := by
  dsimp only [t74676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113471_ok,t113472_ok,t113473_ok,t113474_ok]
  decide +kernel
def t74675 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74675_ok : checkTreeNode 12 85 10 [3,1,0,8,0,6,9,5,7,0,2] [] [] t74675 = true := by
  decide +kernel
def t74674 : CertTree := (.branch false t113467 [(2,t113468),(6,t113469),(9,t113470)])
theorem t74674_ok : checkTreeNode 12 85 10 [3,1,0,8,9,6,0,5,7,0,2] [] [] t74674 = true := by
  dsimp only [t74674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113467_ok,t113468_ok,t113469_ok,t113470_ok]
  decide +kernel
def t74673 : CertTree := (.dual 10003 [(426,p 0xb96a48b520990730f18a40c51862882942),(106,p 0xb96a49120e61a3148),(1596,p 0xb96a49120e61a2948),(106,p 0x16a51120e61a2948),(213,p 0x16a50739c294a)] [])
theorem t74673_ok : checkTreeNode 12 85 10 [3,1,9,8,0,6,0,5,7,0,2] [] [] t74673 = true := by
  decide +kernel
def t74672 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t74672_ok : checkTreeNode 12 85 10 [3,1,0,8,0,6,0,5,7,0,2] [9] [] t74672 = true := by
  decide +kernel
def t74671 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t74671_ok : checkTreeNode 12 85 10 [3,1,0,0,0,6,7,5,9,8,2] [] [] t74671 = true := by
  decide +kernel
def t74670 : CertTree := (.advance 9 11 t113466)
theorem t74670_ok : checkTreeNode 12 85 10 [3,1,0,0,9,6,7,5,0,8,2] [] [] t74670 = true := by
  dsimp only [t74670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113466_ok]
  decide +kernel
def t74669 : CertTree := (.advance 9 11 t113465)
theorem t74669_ok : checkTreeNode 12 85 10 [3,1,0,9,0,6,7,5,0,8,2] [] [] t74669 = true := by
  dsimp only [t74669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113465_ok]
  decide +kernel
def t74668 : CertTree := (.conflictDup 1 3 9 11)
theorem t74668_ok : checkTreeNode 12 85 10 [3,1,9,0,0,6,7,5,0,8,2] [] [] t74668 = true := by
  decide +kernel
def t74667 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t74667_ok : checkTreeNode 12 85 10 [3,1,0,0,0,6,7,5,0,8,2] [9] [] t74667 = true := by
  decide +kernel
def t74666 : CertTree := (.branch false t113461 [(2,t113462),(3,t113463),(8,t113464)])
theorem t74666_ok : checkTreeNode 12 85 10 [3,1,0,0,8,6,7,5,0,9,2] [] [] t74666 = true := by
  dsimp only [t74666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113461_ok,t113462_ok,t113463_ok,t113464_ok]
  decide +kernel
def t74665 : CertTree := (.conflictDup 4 6 7 9)
theorem t74665_ok : checkTreeNode 12 85 10 [3,1,0,0,8,6,7,5,9,0,2] [] [] t74665 = true := by
  decide +kernel
def t74664 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t74664_ok : checkTreeNode 12 85 10 [3,1,0,9,8,6,7,5,0,0,2] [] [] t74664 = true := by
  decide +kernel
def t74663 : CertTree := (.conflictDup 0 3 5 7)
theorem t74663_ok : checkTreeNode 12 85 10 [3,1,9,0,8,6,7,5,0,0,2] [] [] t74663 = true := by
  decide +kernel
def t74662 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t74662_ok : checkTreeNode 12 85 10 [3,1,0,0,8,6,7,5,0,0,2] [9] [] t74662 = true := by
  decide +kernel
def t74661 : CertTree := (.branch false t113457 [(2,t113458),(4,t113459),(8,t113460)])
theorem t74661_ok : checkTreeNode 12 85 10 [3,1,0,8,0,6,7,5,0,9,2] [] [] t74661 = true := by
  dsimp only [t74661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113457_ok,t113458_ok,t113459_ok,t113460_ok]
  decide +kernel
def t74660 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74660_ok : checkTreeNode 12 85 10 [3,1,0,8,0,6,7,5,9,0,2] [] [] t74660 = true := by
  decide +kernel
def t74659 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t74659_ok : checkTreeNode 12 85 10 [3,1,0,8,9,6,7,5,0,0,2] [] [] t74659 = true := by
  decide +kernel
def t74658 : CertTree := (.conflictDup 1 4 5 8)
theorem t74658_ok : checkTreeNode 12 85 10 [3,1,9,8,0,6,7,5,0,0,2] [] [] t74658 = true := by
  decide +kernel
def t74657 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t74657_ok : checkTreeNode 12 85 10 [3,1,0,8,0,6,7,5,0,0,2] [9] [] t74657 = true := by
  decide +kernel
def t74656 : CertTree := (.advance 9 11 t113456)
theorem t74656_ok : checkTreeNode 12 85 10 [3,1,0,0,7,6,0,5,9,8,2] [] [] t74656 = true := by
  dsimp only [t74656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113456_ok]
  decide +kernel
def t74655 : CertTree := (.advance 9 11 t113455)
theorem t74655_ok : checkTreeNode 12 85 10 [3,1,0,0,7,6,9,5,0,8,2] [] [] t74655 = true := by
  dsimp only [t74655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113455_ok]
  decide +kernel
def t74654 : CertTree := (.advance 9 11 t113454)
theorem t74654_ok : checkTreeNode 12 85 10 [3,1,0,9,7,6,0,5,0,8,2] [] [] t74654 = true := by
  dsimp only [t74654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113454_ok]
  decide +kernel
def t74653 : CertTree := (.conflictDup 1 3 9 11)
theorem t74653_ok : checkTreeNode 12 85 10 [3,1,9,0,7,6,0,5,0,8,2] [] [] t74653 = true := by
  decide +kernel
def t74652 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t74652_ok : checkTreeNode 12 85 10 [3,1,0,0,7,6,0,5,0,8,2] [9] [] t74652 = true := by
  decide +kernel
def t74651 : CertTree := (.branch false t113450 [(2,t113451),(6,t113452),(8,t113453)])
theorem t74651_ok : checkTreeNode 12 85 10 [3,1,0,8,7,6,0,5,0,9,2] [] [] t74651 = true := by
  dsimp only [t74651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113450_ok,t113451_ok,t113452_ok,t113453_ok]
  decide +kernel
def t74650 : CertTree := (.branch false t113446 [(2,t113447),(6,t113448),(9,t113449)])
theorem t74650_ok : checkTreeNode 12 85 10 [3,1,0,8,7,6,0,5,9,0,2] [] [] t74650 = true := by
  dsimp only [t74650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113446_ok,t113447_ok,t113448_ok,t113449_ok]
  decide +kernel
def t74649 : CertTree := (.conflictDup 3 5 5 7)
theorem t74649_ok : checkTreeNode 12 85 10 [3,1,0,8,7,6,9,5,0,0,2] [] [] t74649 = true := by
  decide +kernel
def t74648 : CertTree := (.conflictDup 0 3 4 6)
theorem t74648_ok : checkTreeNode 12 85 10 [3,1,9,8,7,6,0,5,0,0,2] [] [] t74648 = true := by
  decide +kernel
def t74647 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t74647_ok : checkTreeNode 12 85 10 [3,1,0,8,7,6,0,5,0,0,2] [9] [] t74647 = true := by
  decide +kernel
def t74646 : CertTree := (.advance 9 11 t113445)
theorem t74646_ok : checkTreeNode 12 85 10 [3,1,0,7,0,6,0,5,9,8,2] [] [] t74646 = true := by
  dsimp only [t74646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113445_ok]
  decide +kernel
def t74645 : CertTree := (.advance 9 11 t113444)
theorem t74645_ok : checkTreeNode 12 85 10 [3,1,0,7,0,6,9,5,0,8,2] [] [] t74645 = true := by
  dsimp only [t74645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113444_ok]
  decide +kernel
def t74644 : CertTree := (.advance 9 11 t113443)
theorem t74644_ok : checkTreeNode 12 85 10 [3,1,0,7,9,6,0,5,0,8,2] [] [] t74644 = true := by
  dsimp only [t74644, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113443_ok]
  decide +kernel
def t74643 : CertTree := (.conflictDup 1 3 9 11)
theorem t74643_ok : checkTreeNode 12 85 10 [3,1,9,7,0,6,0,5,0,8,2] [] [] t74643 = true := by
  decide +kernel
def t74642 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t74642_ok : checkTreeNode 12 85 10 [3,1,0,7,0,6,0,5,0,8,2] [9] [] t74642 = true := by
  decide +kernel
def t74641 : CertTree := (.branch false t113439 [(2,t113440),(4,t113441),(6,t113442)])
theorem t74641_ok : checkTreeNode 12 85 10 [3,1,0,7,0,6,0,5,8,9,2] [] [] t74641 = true := by
  dsimp only [t74641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113439_ok,t113440_ok,t113441_ok,t113442_ok]
  decide +kernel
def t74640 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74640_ok : checkTreeNode 12 85 10 [3,1,0,7,0,6,9,5,8,0,2] [] [] t74640 = true := by
  decide +kernel
def t74639 : CertTree := (.branch false t113435 [(2,t113436),(6,t113437),(9,t113438)])
theorem t74639_ok : checkTreeNode 12 85 10 [3,1,0,7,9,6,0,5,8,0,2] [] [] t74639 = true := by
  dsimp only [t74639, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113435_ok,t113436_ok,t113437_ok,t113438_ok]
  decide +kernel
def t74638 : CertTree := (.conflictDup 0 3 7 9)
theorem t74638_ok : checkTreeNode 12 85 10 [3,1,9,7,0,6,0,5,8,0,2] [] [] t74638 = true := by
  decide +kernel
def t74637 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t74637_ok : checkTreeNode 12 85 10 [3,1,0,7,0,6,0,5,8,0,2] [9] [] t74637 = true := by
  decide +kernel
def t74636 : CertTree := (.branch false t113431 [(2,t113432),(4,t113433),(8,t113434)])
theorem t74636_ok : checkTreeNode 12 85 10 [3,1,0,7,0,6,8,5,0,9,2] [] [] t74636 = true := by
  dsimp only [t74636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113431_ok,t113432_ok,t113433_ok,t113434_ok]
  decide +kernel
def t74635 : CertTree := (.conflictDup 5 7 7 9)
theorem t74635_ok : checkTreeNode 12 85 10 [3,1,0,7,0,6,8,5,9,0,2] [] [] t74635 = true := by
  decide +kernel
def t74634 : CertTree := (.dual 10 [(1,p 0x2eb96940b49c4a4c34518828c2)] [])
theorem t74634_ok : checkTreeNode 12 85 10 [3,1,0,7,9,6,8,5,0,0,2] [] [] t74634 = true := by
  decide +kernel
def t74633 : CertTree := (.conflictDup 0 3 6 8)
theorem t74633_ok : checkTreeNode 12 85 10 [3,1,9,7,0,6,8,5,0,0,2] [] [] t74633 = true := by
  decide +kernel
def t74632 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t74632_ok : checkTreeNode 12 85 10 [3,1,0,7,0,6,8,5,0,0,2] [9] [] t74632 = true := by
  decide +kernel
def t74631 : CertTree := (.branch false t113427 [(2,t113428),(6,t113429),(8,t113430)])
theorem t74631_ok : checkTreeNode 12 85 10 [3,1,0,7,8,6,0,5,0,9,2] [] [] t74631 = true := by
  dsimp only [t74631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113427_ok,t113428_ok,t113429_ok,t113430_ok]
  decide +kernel
def t74630 : CertTree := (.conflictDup 4 6 7 9)
theorem t74630_ok : checkTreeNode 12 85 10 [3,1,0,7,8,6,0,5,9,0,2] [] [] t74630 = true := by
  decide +kernel
def t74629 : CertTree := (.conflictDup 4 6 6 8)
theorem t74629_ok : checkTreeNode 12 85 10 [3,1,0,7,8,6,9,5,0,0,2] [] [] t74629 = true := by
  decide +kernel
def t74628 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c8),(1,p 0xbae5a504c839839ca),(2,p 0xbae5a5044839839ca),(3,p 0x172d292239cc),(1,p 0xb52839ce)] [])
theorem t74628_ok : checkTreeNode 12 85 10 [3,1,9,7,8,6,0,5,0,0,2] [] [] t74628 = true := by
  decide +kernel
def t74627 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t74627_ok : checkTreeNode 12 85 10 [3,1,0,7,8,6,0,5,0,0,2] [9] [] t74627 = true := by
  decide +kernel
def t74626 : CertTree := (.conflictDup 0 3 9 11)
theorem t74626_ok : checkTreeNode 12 85 10 [3,1,7,0,0,6,0,5,0,9,2] [] [] t74626 = true := by
  decide +kernel
def t74625 : CertTree := (.branch false t113422 [(3,t113423),(4,t113424),(6,t113425),(9,t113426)])
theorem t74625_ok : checkTreeNode 12 85 10 [3,1,7,0,0,6,0,5,9,0,2] [] [] t74625 = true := by
  dsimp only [t74625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113422_ok,t113423_ok,t113424_ok,t113425_ok,t113426_ok]
  decide +kernel
def t74624 : CertTree := (.dual 4 [(1,p 0x2e992940d24420c2104),(1,p 0x1725291a2108)] [])
theorem t74624_ok : checkTreeNode 12 85 10 [3,1,7,0,0,6,9,5,0,0,2] [] [] t74624 = true := by
  decide +kernel
def t74623 : CertTree := (.dual 10001 [(625,p 0x175cb4a0992730839468c41862082902),(938,p 0xba64a504473982108),(937,p 0x2e992940739c2108),(1250,p 0xb92948739c2108)] [])
theorem t74623_ok : checkTreeNode 12 85 10 [3,1,7,0,9,6,0,5,0,0,2] [] [] t74623 = true := by
  decide +kernel
def t74622 : CertTree := (.dual 10003 [(426,p 0x175cb4a0990730f18a40c51862882942),(106,p 0x2eb92941120e61a3148),(1596,p 0x2eb92941120e61a2948),(106,p 0x2e992941120e61a2948),(213,p 0x16a50739c294a)] [])
theorem t74622_ok : checkTreeNode 12 85 10 [3,1,7,9,0,6,0,5,0,0,2] [] [] t74622 = true := by
  decide +kernel
def t74621 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t74621_ok : checkTreeNode 12 85 10 [3,1,7,0,0,6,0,5,0,0,2] [9] [] t74621 = true := by
  decide +kernel
def t40192 : CertTree := (.dual 8 [(1,p 0x2641cc34d24418818c2),(1,p 0x2239cc34b1c318818c2),(1,p 0x162108)] [])
theorem t40192_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,0,5,8,7,2] [] [] t40192 = true := by
  decide +kernel
def t40191 : CertTree := (.advance 9 11 t74684)
theorem t40191_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,8,5,0,7,2] [] [] t40191 = true := by
  dsimp only [t40191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74684_ok]
  decide +kernel
def t40190 : CertTree := (.advance 9 11 t74683)
theorem t40190_ok : checkTreeNode 12 85 9 [3,1,0,0,8,6,0,5,0,7,2] [] [] t40190 = true := by
  dsimp only [t40190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74683_ok]
  decide +kernel
def t40189 : CertTree := (.advance 9 11 t74682)
theorem t40189_ok : checkTreeNode 12 85 9 [3,1,0,8,0,6,0,5,0,7,2] [] [] t40189 = true := by
  dsimp only [t40189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74682_ok]
  decide +kernel
def t40188 : CertTree := (.conflictDup 1 3 9 11)
theorem t40188_ok : checkTreeNode 12 85 9 [3,1,8,0,0,6,0,5,0,7,2] [] [] t40188 = true := by
  decide +kernel
def t40187 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t40187_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,0,5,0,7,2] [8] [] t40187 = true := by
  decide +kernel
def t40186 : CertTree := (.dual 8 [(1,p 0x2641cc34d24418818c2),(1,p 0x2239cc34b1c318818c2),(1,p 0x162108)] [])
theorem t40186_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,0,5,7,8,2] [] [] t40186 = true := by
  decide +kernel
def t40185 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t40185_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,8,5,7,0,2] [] [] t40185 = true := by
  decide +kernel
def t40184 : CertTree := (.branch false t74677 [(2,t74678),(3,t74679),(6,t74680),(9,t74681)])
theorem t40184_ok : checkTreeNode 12 85 9 [3,1,0,0,8,6,0,5,7,0,2] [] [] t40184 = true := by
  dsimp only [t40184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74677_ok,t74678_ok,t74679_ok,t74680_ok,t74681_ok]
  decide +kernel
def t40183 : CertTree := (.branch false t74672 [(2,t74673),(4,t74674),(6,t74675),(9,t74676)])
theorem t40183_ok : checkTreeNode 12 85 9 [3,1,0,8,0,6,0,5,7,0,2] [] [] t40183 = true := by
  dsimp only [t40183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74672_ok,t74673_ok,t74674_ok,t74675_ok,t74676_ok]
  decide +kernel
def t40182 : CertTree := (.conflictDup 0 3 7 9)
theorem t40182_ok : checkTreeNode 12 85 9 [3,1,8,0,0,6,0,5,7,0,2] [] [] t40182 = true := by
  decide +kernel
def t40181 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t40181_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,0,5,7,0,2] [8] [] t40181 = true := by
  decide +kernel
def t40180 : CertTree := (.branch false t74667 [(2,t74668),(3,t74669),(4,t74670),(8,t74671)])
theorem t40180_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,7,5,0,8,2] [] [] t40180 = true := by
  dsimp only [t40180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74667_ok,t74668_ok,t74669_ok,t74670_ok,t74671_ok]
  decide +kernel
def t40179 : CertTree := (.conflictDup 5 7 7 9)
theorem t40179_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,7,5,8,0,2] [] [] t40179 = true := by
  decide +kernel
def t40178 : CertTree := (.branch false t74662 [(2,t74663),(3,t74664),(8,t74665),(9,t74666)])
theorem t40178_ok : checkTreeNode 12 85 9 [3,1,0,0,8,6,7,5,0,0,2] [] [] t40178 = true := by
  dsimp only [t40178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74662_ok,t74663_ok,t74664_ok,t74665_ok,t74666_ok]
  decide +kernel
def t40177 : CertTree := (.branch false t74657 [(2,t74658),(4,t74659),(8,t74660),(9,t74661)])
theorem t40177_ok : checkTreeNode 12 85 9 [3,1,0,8,0,6,7,5,0,0,2] [] [] t40177 = true := by
  dsimp only [t40177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74657_ok,t74658_ok,t74659_ok,t74660_ok,t74661_ok]
  decide +kernel
def t40176 : CertTree := (.conflictDup 0 3 6 8)
theorem t40176_ok : checkTreeNode 12 85 9 [3,1,8,0,0,6,7,5,0,0,2] [] [] t40176 = true := by
  decide +kernel
def t40175 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t40175_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,7,5,0,0,2] [8] [] t40175 = true := by
  decide +kernel
def t40174 : CertTree := (.branch false t74652 [(2,t74653),(3,t74654),(6,t74655),(8,t74656)])
theorem t40174_ok : checkTreeNode 12 85 9 [3,1,0,0,7,6,0,5,0,8,2] [] [] t40174 = true := by
  dsimp only [t40174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74652_ok,t74653_ok,t74654_ok,t74655_ok,t74656_ok]
  decide +kernel
def t40173 : CertTree := (.conflictDup 4 6 7 9)
theorem t40173_ok : checkTreeNode 12 85 9 [3,1,0,0,7,6,0,5,8,0,2] [] [] t40173 = true := by
  decide +kernel
def t40172 : CertTree := (.conflictDup 4 6 6 8)
theorem t40172_ok : checkTreeNode 12 85 9 [3,1,0,0,7,6,8,5,0,0,2] [] [] t40172 = true := by
  decide +kernel
def t40171 : CertTree := (.branch false t74647 [(2,t74648),(6,t74649),(8,t74650),(9,t74651)])
theorem t40171_ok : checkTreeNode 12 85 9 [3,1,0,8,7,6,0,5,0,0,2] [] [] t40171 = true := by
  dsimp only [t40171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74647_ok,t74648_ok,t74649_ok,t74650_ok,t74651_ok]
  decide +kernel
def t40170 : CertTree := (.dual 16 [(1,p 0x175cb4a0992730839468c41862082902),(3,p 0x2e992940839c2108),(2,p 0xb92948739c2108)] [])
theorem t40170_ok : checkTreeNode 12 85 9 [3,1,8,0,7,6,0,5,0,0,2] [] [] t40170 = true := by
  decide +kernel
def t40169 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t40169_ok : checkTreeNode 12 85 9 [3,1,0,0,7,6,0,5,0,0,2] [8] [] t40169 = true := by
  decide +kernel
def t40168 : CertTree := (.branch false t74642 [(2,t74643),(4,t74644),(6,t74645),(8,t74646)])
theorem t40168_ok : checkTreeNode 12 85 9 [3,1,0,7,0,6,0,5,0,8,2] [] [] t40168 = true := by
  dsimp only [t40168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74642_ok,t74643_ok,t74644_ok,t74645_ok,t74646_ok]
  decide +kernel
def t40167 : CertTree := (.branch false t74637 [(2,t74638),(4,t74639),(6,t74640),(9,t74641)])
theorem t40167_ok : checkTreeNode 12 85 9 [3,1,0,7,0,6,0,5,8,0,2] [] [] t40167 = true := by
  dsimp only [t40167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74637_ok,t74638_ok,t74639_ok,t74640_ok,t74641_ok]
  decide +kernel
def t40166 : CertTree := (.branch false t74632 [(2,t74633),(4,t74634),(8,t74635),(9,t74636)])
theorem t40166_ok : checkTreeNode 12 85 9 [3,1,0,7,0,6,8,5,0,0,2] [] [] t40166 = true := by
  dsimp only [t40166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74632_ok,t74633_ok,t74634_ok,t74635_ok,t74636_ok]
  decide +kernel
def t40165 : CertTree := (.branch false t74627 [(2,t74628),(6,t74629),(8,t74630),(9,t74631)])
theorem t40165_ok : checkTreeNode 12 85 9 [3,1,0,7,8,6,0,5,0,0,2] [] [] t40165 = true := by
  dsimp only [t40165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74627_ok,t74628_ok,t74629_ok,t74630_ok,t74631_ok]
  decide +kernel
def t40164 : CertTree := (.dual 10000 [(89,p 0x175cb4a099273111ca40c51862883142),(804,p 0x5d72d282641cc3c62902946),(357,p 0x2eb92941120e61a2948),(625,p 0xb9694911ce61a2948),(357,p 0xb9294911ce61a2948)] [])
theorem t40164_ok : checkTreeNode 12 85 9 [3,1,8,7,0,6,0,5,0,0,2] [] [] t40164 = true := by
  decide +kernel
def t40163 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t40163_ok : checkTreeNode 12 85 9 [3,1,0,7,0,6,0,5,0,0,2] [8] [] t40163 = true := by
  decide +kernel
def t40162 : CertTree := (.branch false t74621 [(3,t74622),(4,t74623),(6,t74624),(8,t74625),(9,t74626)])
theorem t40162_ok : checkTreeNode 12 85 9 [3,1,7,0,0,6,0,5,0,0,2] [] [] t40162 = true := by
  dsimp only [t40162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74621_ok,t74622_ok,t74623_ok,t74624_ok,t74625_ok,t74626_ok]
  decide +kernel
def t19797 : CertTree := (.branch false t40187 [(2,t40188),(3,t40189),(4,t40190),(6,t40191),(8,t40192)])
theorem t19797_ok : checkTreeNode 12 85 8 [3,1,0,0,0,6,0,5,0,7,2] [] [] t19797 = true := by
  dsimp only [t19797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40187_ok,t40188_ok,t40189_ok,t40190_ok,t40191_ok,t40192_ok]
  decide +kernel
def t19796 : CertTree := (.branch false t40181 [(2,t40182),(3,t40183),(4,t40184),(6,t40185),(9,t40186)])
theorem t19796_ok : checkTreeNode 12 85 8 [3,1,0,0,0,6,0,5,7,0,2] [] [] t19796 = true := by
  dsimp only [t19796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40181_ok,t40182_ok,t40183_ok,t40184_ok,t40185_ok,t40186_ok]
  decide +kernel
def t19795 : CertTree := (.branch false t40175 [(2,t40176),(3,t40177),(4,t40178),(8,t40179),(9,t40180)])
theorem t19795_ok : checkTreeNode 12 85 8 [3,1,0,0,0,6,7,5,0,0,2] [] [] t19795 = true := by
  dsimp only [t19795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40175_ok,t40176_ok,t40177_ok,t40178_ok,t40179_ok,t40180_ok]
  decide +kernel
def t19794 : CertTree := (.branch false t40169 [(2,t40170),(3,t40171),(6,t40172),(8,t40173),(9,t40174)])
theorem t19794_ok : checkTreeNode 12 85 8 [3,1,0,0,7,6,0,5,0,0,2] [] [] t19794 = true := by
  dsimp only [t19794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40169_ok,t40170_ok,t40171_ok,t40172_ok,t40173_ok,t40174_ok]
  decide +kernel
def t19793 : CertTree := (.branch false t40163 [(2,t40164),(4,t40165),(6,t40166),(8,t40167),(9,t40168)])
theorem t19793_ok : checkTreeNode 12 85 8 [3,1,0,7,0,6,0,5,0,0,2] [] [] t19793 = true := by
  dsimp only [t19793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40163_ok,t40164_ok,t40165_ok,t40166_ok,t40167_ok,t40168_ok]
  decide +kernel
def t19792 : CertTree := (.advance 1 3 t40162)
theorem t19792_ok : checkTreeNode 12 85 8 [3,1,7,0,0,6,0,5,0,0,2] [] [] t19792 = true := by
  dsimp only [t19792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40162_ok]
  decide +kernel
def t19791 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t19791_ok : checkTreeNode 12 85 8 [3,1,0,0,0,6,0,5,0,0,2] [7] [] t19791 = true := by
  decide +kernel
def t9085 : CertTree := (.branch false t19791 [(2,t19792),(3,t19793),(4,t19794),(6,t19795),(8,t19796),(9,t19797)])
theorem t9085_ok : checkTreeNode 12 85 7 [3,1,0,0,0,6,0,5,0,0,2] [] [] t9085 = true := by
  dsimp only [t9085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19791_ok,t19792_ok,t19793_ok,t19794_ok,t19795_ok,t19796_ok,t19797_ok]
  decide +kernel
end Pure12L85
