import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t184860 : CertTree := (.conflictDup 5 7 8 11)
theorem t184860_ok : checkTreeNode 12 85 13 [7,1,0,0,4,6,11,9,12,3,2] [] [] t184860 = true := by
  decide +kernel
def t184859 : CertTree := (.dual 10003 [(566,p 0x172d2816938b4985a4a3c718830c2),(189,p 0x5cb4a0524e34618828c2)] [])
theorem t184859_ok : checkTreeNode 12 85 13 [7,1,0,12,4,6,11,9,0,3,2] [] [] t184859 = true := by
  decide +kernel
def t184858 : CertTree := (.conflictDup 0 3 6 8)
theorem t184858_ok : checkTreeNode 12 85 13 [7,1,12,0,4,6,11,9,0,3,2] [] [] t184858 = true := by
  decide +kernel
def t184857 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t184857_ok : checkTreeNode 12 85 13 [7,1,0,0,4,6,11,9,0,3,2] [12] [] t184857 = true := by
  decide +kernel
def t184856 : CertTree := (.conflictDup 3 5 8 10)
theorem t184856_ok : checkTreeNode 12 85 13 [7,1,0,11,4,6,0,9,12,3,2] [] [] t184856 = true := by
  decide +kernel
def t184855 : CertTree := (.conflictDup 3 6 6 8)
theorem t184855_ok : checkTreeNode 12 85 13 [7,1,0,11,4,6,12,9,0,3,2] [] [] t184855 = true := by
  decide +kernel
def t184854 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t184854_ok : checkTreeNode 12 85 13 [7,1,12,11,4,6,0,9,0,3,2] [] [] t184854 = true := by
  decide +kernel
def t184853 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t184853_ok : checkTreeNode 12 85 13 [7,1,0,11,4,6,0,9,0,3,2] [12] [] t184853 = true := by
  decide +kernel
def t155544 : CertTree := (.dual 5 [(1,p 0x1120e60e728d24418818c2)] [])
theorem t155544_ok : checkTreeNode 12 85 12 [7,1,0,0,4,6,0,9,11,3,2] [] [] t155544 = true := by
  decide +kernel
def t155543 : CertTree := (.branch false t184857 [(2,t184858),(3,t184859),(8,t184860)])
theorem t155543_ok : checkTreeNode 12 85 12 [7,1,0,0,4,6,11,9,0,3,2] [] [] t155543 = true := by
  dsimp only [t155543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184857_ok,t184858_ok,t184859_ok,t184860_ok]
  decide +kernel
def t155542 : CertTree := (.branch false t184853 [(2,t184854),(6,t184855),(8,t184856)])
theorem t155542_ok : checkTreeNode 12 85 12 [7,1,0,11,4,6,0,9,0,3,2] [] [] t155542 = true := by
  dsimp only [t155542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184853_ok,t184854_ok,t184855_ok,t184856_ok]
  decide +kernel
def t155541 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t155541_ok : checkTreeNode 12 85 12 [7,1,11,0,4,6,0,9,0,3,2] [] [] t155541 = true := by
  decide +kernel
def t155540 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t155540_ok : checkTreeNode 12 85 12 [7,1,0,0,4,6,0,9,0,3,2] [11] [] t155540 = true := by
  decide +kernel
def t115519 : CertTree := (.branch false t155540 [(2,t155541),(3,t155542),(6,t155543),(8,t155544)])
theorem t115519_ok : checkTreeNode 12 85 11 [7,1,0,0,4,6,0,9,0,3,2] [] [] t115519 = true := by
  dsimp only [t115519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t155540_ok,t155541_ok,t155542_ok,t155543_ok,t155544_ok]
  decide +kernel
def t76265 : CertTree := (.dual 2 [(1,p 0x44739c48e18c4),(1,p 0x44739c2108)] [])
theorem t76265_ok : checkTreeNode 12 85 10 [7,1,0,0,4,6,0,0,9,3,2] [] [] t76265 = true := by
  decide +kernel
def t76264 : CertTree := (.advance 4 6 t115519)
theorem t76264_ok : checkTreeNode 12 85 10 [7,1,0,0,4,6,0,9,0,3,2] [] [] t76264 = true := by
  dsimp only [t76264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115519_ok]
  decide +kernel
def t76263 : CertTree := (.dual 10000 [(3333,p 0x2e890838d1c318818c2),(3334,p 0x4210)] [])
theorem t76263_ok : checkTreeNode 12 85 10 [7,1,0,0,4,6,9,0,0,3,2] [] [] t76263 = true := by
  decide +kernel
def t76262 : CertTree := (.dual 9999 [(714,p 0xbae990730839439c834618830c2),(715,p 0x5511ce70e18c4),(3571,p 0x9a239ce)] [])
theorem t76262_ok : checkTreeNode 12 85 10 [7,1,0,9,4,6,0,0,0,3,2] [] [] t76262 = true := by
  decide +kernel
def t76261 : CertTree := (.conflictDup 1 3 4 6)
theorem t76261_ok : checkTreeNode 12 85 10 [7,1,9,0,4,6,0,0,0,3,2] [] [] t76261 = true := by
  decide +kernel
def t76260 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t76260_ok : checkTreeNode 12 85 10 [7,1,0,0,4,6,0,0,0,3,2] [9] [] t76260 = true := by
  decide +kernel
def t41138 : CertTree := (.branch false t76260 [(2,t76261),(3,t76262),(6,t76263),(7,t76264),(8,t76265)])
theorem t41138_ok : checkTreeNode 12 85 9 [7,1,0,0,4,6,0,0,0,3,2] [] [] t41138 = true := by
  dsimp only [t41138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76260_ok,t76261_ok,t76262_ok,t76263_ok,t76264_ok,t76265_ok]
  decide +kernel
def t20210 : CertTree := (.conflictDup 4 6 8 10)
theorem t20210_ok : checkTreeNode 12 85 8 [0,1,0,0,4,6,0,0,7,3,2] [] [] t20210 = true := by
  decide +kernel
def t20209 : CertTree := (.dual 10003 [(455,p 0x172d282a41cc20e51a58a3109),(454,p 0x172d282641cc20e51a58a3109),(455,p 0x172d282641cc20e51a4883109),(454,p 0x5),(3637,p 0x3)] [])
theorem t20209_ok : checkTreeNode 12 85 8 [0,1,0,0,4,6,0,7,0,3,2] [] [] t20209 = true := by
  decide +kernel
def t20208 : CertTree := (.dual 10000 [(106,p 0x175cb41c5a0c2d052288e310f),(639,p 0x175cb41c420c21051e58a310b),(851,p 0x5d12107163863107),(106,p 0x129485),(3298,p 0x3)] [])
theorem t20208_ok : checkTreeNode 12 85 8 [0,1,0,0,4,6,7,0,0,3,2] [] [] t20208 = true := by
  decide +kernel
def t20207 : CertTree := (.dual 10004 [(146,p 0x175d72ce610728839078e310d),(631,p 0x175d520e60e728739058a3109),(485,p 0xbae89073073944883109),(49,p 0xa4a478e7305),(97,p 0x29290e7385),(4369,p 0x3)] [])
theorem t20207_ok : checkTreeNode 12 85 8 [0,1,0,7,4,6,0,0,0,3,2] [] [] t20207 = true := by
  decide +kernel
def t20206 : CertTree := (.dual 48 [(2,p 0x175d724e610728f18830a410b),(1,p 0x175d320e60e728d1483084109),(2,p 0x175d120e60e728d1083084109),(3,p 0x174511ce60a4207),(1,p 0x111ce7084205),(15,p 0x3)] [])
theorem t20206_ok : checkTreeNode 12 85 8 [0,1,7,0,4,6,0,0,0,3,2] [] [] t20206 = true := by
  decide +kernel
def t20205 : CertTree := (.advance 0 2 t41138)
theorem t20205_ok : checkTreeNode 12 85 8 [7,1,0,0,4,6,0,0,0,3,2] [] [] t20205 = true := by
  dsimp only [t20205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t41138_ok]
  decide +kernel
def t20204 : CertTree := (.dual 48 [(2,p 0x2ebae49cc20e51e68a310b),(1,p 0x2eba641cc1ce51a5883109),(2,p 0x2eba241cc1ce51a4883109),(3,p 0x174511ce6163863107),(1,p 0x111ce7084205),(15,p 0x3)] [])
theorem t20204_ok : checkTreeNode 12 85 8 [0,1,0,0,4,6,0,0,0,3,2] [7] [] t20204 = true := by
  decide +kernel
def t9187 : CertTree := (.dual 48 [(2,p 0x5d75c939889e68a310b),(1,p 0x5d74c839879a5883109),(2,p 0x5d744839879a4883109),(3,p 0x5d14473986963863107),(1,p 0x44739c5884205),(15,p 0x3)] [])
theorem t9187_ok : checkTreeNode 12 85 7 [0,1,0,0,0,4,0,0,0,3,2] [6] [] t9187 = true := by
  decide +kernel
def t9186 : CertTree := (.dual 10002 [(488,p 0x175d320c51e68a310b),(488,p 0x1344f18c5163863107),(731,p 0x133cd18c5163863107),(488,p 0x113cd18c5163863107),(1220,p 0x44f18c6084205)] [])
theorem t9186_ok : checkTreeNode 12 85 7 [0,1,0,0,4,0,0,0,6,3,2] [] [] t9186 = true := by
  decide +kernel
def t9185 : CertTree := (.dual 7 [(1,p 0x2e5a504d120c51a58a3107)] [])
theorem t9185_ok : checkTreeNode 12 85 7 [0,1,0,0,4,0,0,6,0,3,2] [] [] t9185 = true := by
  decide +kernel
def t9184 : CertTree := (.dual 10000 [(833,p 0x2eb96839120c51e58a310b),(834,p 0x2e890838f1cc5163863107)] [])
theorem t9184_ok : checkTreeNode 12 85 7 [0,1,0,0,4,0,6,0,0,3,2] [] [] t9184 = true := by
  decide +kernel
def t9183 : CertTree := (.branch false t20204 [(0,t20205),(2,t20206),(3,t20207),(6,t20208),(7,t20209),(8,t20210)])
theorem t9183_ok : checkTreeNode 12 85 7 [0,1,0,0,4,6,0,0,0,3,2] [] [] t9183 = true := by
  dsimp only [t9183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20204_ok,t20205_ok,t20206_ok,t20207_ok,t20208_ok,t20209_ok,t20210_ok]
  decide +kernel
end Pure12L85
