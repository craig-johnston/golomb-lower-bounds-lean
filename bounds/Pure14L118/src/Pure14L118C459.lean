import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32288 : Forces 14 118 11 [1,3,9,0,8,0,6,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c831478c41852082902),(2,p 0xdb6aaa4a0e44731468841842082102),(2,p 0xdaa9a6420e3c63142108)] ?_
  decide +kernel

theorem step32289 : Forces 14 118 11 [1,3,9,10,8,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step32290 : Forces 14 118 11 [1,3,9,0,8,10,6,0,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5d54c84202108)] ?_
  decide +kernel

theorem step32291 : Forces 14 118 11 [1,3,9,0,8,0,6,10,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2ea9294863182108)] ?_
  decide +kernel

theorem step60408 : Forces 14 118 12 [1,3,9,0,8,0,6,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c831478c41852082902),(2,p 0x6db29492a4a0e44731468841842082102),(2,p 0x1b294a26420e3c63142108)] ?_
  decide +kernel

theorem step60409 : Forces 14 118 12 [1,3,9,11,8,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4c83143988),(715,p 0x36c94a493250722398a)] ?_
  decide +kernel

theorem step60410 : Forces 14 118 12 [1,3,9,0,8,11,6,0,10,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5084202108)] ?_
  decide +kernel

theorem step60411 : Forces 14 118 12 [1,3,9,0,8,0,6,11,10,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5063182108)] ?_
  decide +kernel

theorem step166270 : Forces 14 118 15 [1,3,9,0,8,0,6,0,10,11,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step166271 : Forces 14 118 15 [1,3,9,14,8,0,6,0,10,11,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a4a0e4473143188)] ?_
  decide +kernel

theorem step176502 : Forces 14 118 16 [1,3,9,0,8,14,6,0,10,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step176503 : Forces 14 118 16 [1,3,9,15,8,14,6,0,10,11,0,5,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step176504 : Forces 14 118 16 [1,3,9,0,8,14,6,15,10,11,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step176505 : Forces 14 118 16 [1,3,9,0,8,14,6,0,10,11,15,5,2] [] Required := by
  refine collision 4 6 10 13 22 ?_
  decide +kernel

theorem step166272 : Forces 14 118 15 [1,3,9,0,8,14,6,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step176502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176503⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176504⟩, True.intro⟩, True.intro⟩, step176505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176506 : Forces 14 118 16 [1,3,9,0,8,0,6,14,10,11,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step176507 : Forces 14 118 16 [1,3,9,15,8,0,6,14,10,11,0,5,2] [] Required := by
  refine collision 1 5 7 10 35 ?_
  decide +kernel

theorem step176508 : Forces 14 118 16 [1,3,9,0,8,15,6,14,10,11,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step176509 : Forces 14 118 16 [1,3,9,0,8,0,6,14,10,11,15,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step166273 : Forces 14 118 15 [1,3,9,0,8,0,6,14,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step176506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176507⟩, True.intro⟩, step176508⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166274 : Forces 14 118 15 [1,3,9,0,8,0,6,0,10,11,14,5,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step144170 : Forces 14 118 14 [1,3,9,0,8,0,6,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step166270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step166271⟩, True.intro⟩, step166272⟩, True.intro⟩, step166273⟩, True.intro⟩, True.intro⟩, step166274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104160 : Forces 14 118 13 [1,3,9,0,8,0,6,0,10,11,0,5,2] [] Required := by
  refine advance 0 3 ?_ step144170
  decide +kernel

theorem step60412 : Forces 14 118 12 [1,3,9,0,8,0,6,0,10,11,0,5,2] [] Required := by
  refine advance 1 3 ?_ step104160
  decide +kernel

theorem step60413 : Forces 14 118 12 [1,3,9,0,8,0,6,0,10,0,11,5,2] [] Required := by
  refine priced 1 [(1,p 0x294a1084063182108)] ?_
  decide +kernel

theorem step32292 : Forces 14 118 11 [1,3,9,0,8,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step60408 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60409⟩, True.intro⟩, step60410⟩, True.intro⟩, step60411⟩, True.intro⟩, step60412⟩, step60413⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60414 : Forces 14 118 12 [1,3,9,0,8,0,6,0,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c831478c41852082902),(2,p 0x6cd5a8aaa4a0e44731468841842082102),(2,p 0xd5ac9a6420e3c63142108)] ?_
  decide +kernel

theorem step60415 : Forces 14 118 12 [1,3,9,11,8,0,6,0,0,10,0,5,2] [] Required := by
  refine priced 10001 [(714,p 0x6cd5a8daa520e4c83143988),(715,p 0x3662d4553250722398a)] ?_
  decide +kernel

theorem step60416 : Forces 14 118 12 [1,3,9,0,8,11,6,0,0,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5ad64c84202108)] ?_
  decide +kernel

theorem step60417 : Forces 14 118 12 [1,3,9,0,8,0,6,11,0,10,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1294863182108)] ?_
  decide +kernel

theorem step166275 : Forces 14 118 15 [1,3,9,0,8,0,6,0,11,10,0,5,2] [14] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e4c831478c41852082902),(2,p 0x1b356a2a4a0e44731468841842082102),(2,p 0x356b26420e3c63142108)] ?_
  decide +kernel

theorem step166276 : Forces 14 118 15 [1,3,9,14,8,0,6,0,11,10,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x1b356a2a4a0e4473143188)] ?_
  decide +kernel

theorem step176510 : Forces 14 118 16 [1,3,9,0,8,14,6,0,11,10,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab497290712830841478c41852082902),(2,p 0x6cd5a8a92838841868841842082102),(2,p 0x6ad64c841c2108)] ?_
  decide +kernel

theorem step176511 : Forces 14 118 16 [1,3,9,15,8,14,6,0,11,10,0,5,2] [] Required := by
  refine collision 0 4 4 7 28 ?_
  decide +kernel

theorem step176512 : Forces 14 118 16 [1,3,9,0,8,14,6,15,11,10,0,5,2] [] Required := by
  refine collision 6 8 8 10 21 ?_
  decide +kernel

theorem step176513 : Forces 14 118 16 [1,3,9,0,8,14,6,0,11,10,15,5,2] [] Required := by
  refine collision 4 6 10 13 22 ?_
  decide +kernel

theorem step166277 : Forces 14 118 15 [1,3,9,0,8,14,6,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step176510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176511⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176512⟩, True.intro⟩, True.intro⟩, step176513⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176514 : Forces 14 118 16 [1,3,9,0,8,0,6,14,11,10,0,5,2] [15] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step176515 : Forces 14 118 16 [1,3,9,15,8,0,6,14,11,10,0,5,2] [] Required := by
  refine collision 1 5 7 10 35 ?_
  decide +kernel

theorem step176516 : Forces 14 118 16 [1,3,9,0,8,15,6,14,11,10,0,5,2] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step176517 : Forces 14 118 16 [1,3,9,0,8,0,6,14,11,10,15,5,2] [] Required := by
  refine collision 6 8 10 12 20 ?_
  decide +kernel

theorem step166278 : Forces 14 118 15 [1,3,9,0,8,0,6,14,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step176514 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176515⟩, True.intro⟩, step176516⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176517⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166279 : Forces 14 118 15 [1,3,9,0,8,0,6,0,11,10,14,5,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step144171 : Forces 14 118 14 [1,3,9,0,8,0,6,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step166275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step166276⟩, True.intro⟩, step166277⟩, True.intro⟩, step166278⟩, True.intro⟩, True.intro⟩, step166279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104161 : Forces 14 118 13 [1,3,9,0,8,0,6,0,11,10,0,5,2] [] Required := by
  refine advance 0 3 ?_ step144171
  decide +kernel

theorem step60418 : Forces 14 118 12 [1,3,9,0,8,0,6,0,11,10,0,5,2] [] Required := by
  refine advance 1 3 ?_ step104161
  decide +kernel

theorem step60419 : Forces 14 118 12 [1,3,9,0,8,0,6,0,0,10,11,5,2] [] Required := by
  refine priced 9999 [(294,p 0xdae520e44831468a41852082902),(882,p 0xaa6420e3c731458841842082102),(1471,p 0xaa6420e3c63142908)] ?_
  decide +kernel

theorem step32293 : Forces 14 118 11 [1,3,9,0,8,0,6,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step60414 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step60415⟩, True.intro⟩, step60416⟩, True.intro⟩, step60417⟩, step60418⟩, True.intro⟩, step60419⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32294 : Forces 14 118 11 [1,3,9,0,8,0,6,0,0,0,10,5,2] [] Required := by
  refine priced 10001 [(1143,p 0x36aa6420e3c731458a41842082102),(286,p 0x2eaa2420e3c63142108),(571,p 0x2a9a2420e3c63142108),(2000,p 0xaa689083863182108),(286,p 0x2a99084063182108),(571,p 0x154c8420318c)] ?_
  decide +kernel

theorem step17433 : Forces 14 118 10 [1,3,9,0,8,0,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step32289⟩, True.intro⟩, step32290⟩, True.intro⟩, step32291⟩, step32292⟩, step32293⟩, step32294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32295 : Forces 14 118 11 [1,3,0,9,8,0,6,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e4c8314398834518828c2),(2,p 0xdb6aaa4a0e447314318824418820c2),(2,p 0x6d54d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step32296 : Forces 14 118 11 [1,3,10,9,8,0,6,0,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0x1b6db5ca41c99062873103186),(2,p 0xdb6aaa4a0e4473143188),(2,p 0x6d54d321071e318a)] ?_
  decide +kernel

theorem step60420 : Forces 14 118 12 [1,3,0,9,8,10,6,0,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db6b948389418420a34518828c2),(2,p 0x1b6d554941c420c24418820c2),(2,p 0xdaa9a6420e1c318818c2)] ?_
  decide +kernel

theorem step60421 : Forces 14 118 12 [1,3,11,9,8,10,6,0,0,0,0,5,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step60422 : Forces 14 118 12 [1,3,0,9,8,10,6,11,0,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step104162 : Forces 14 118 13 [1,3,0,9,8,10,6,0,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step104163 : Forces 14 118 13 [1,3,12,9,8,10,6,0,11,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step104164 : Forces 14 118 13 [1,3,0,9,8,10,6,12,11,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step104165 : Forces 14 118 13 [1,3,0,9,8,10,6,0,11,12,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1b356a1ab4952907128308414420834518828c2),(527,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step104166 : Forces 14 118 13 [1,3,0,9,8,10,6,0,11,0,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step60423 : Forces 14 118 12 [1,3,0,9,8,10,6,0,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step104162 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104163⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104164⟩, True.intro⟩, step104165⟩, step104166⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104167 : Forces 14 118 13 [1,3,0,9,8,10,6,0,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step104168 : Forces 14 118 13 [1,3,12,9,8,10,6,0,0,11,0,5,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step104169 : Forces 14 118 13 [1,3,0,9,8,10,6,12,0,11,0,5,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step104170 : Forces 14 118 13 [1,3,0,9,8,10,6,0,12,11,0,5,2] [] Required := by
  refine priced 10003 [(526,p 0x1b356a1ab4952907128308414420834518828c2),(527,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step104171 : Forces 14 118 13 [1,3,0,9,8,10,6,0,0,11,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step60424 : Forces 14 118 12 [1,3,0,9,8,10,6,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step104167 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104168⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104169⟩, step104170⟩, True.intro⟩, step104171⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60425 : Forces 14 118 12 [1,3,0,9,8,10,6,0,0,0,11,5,2] [] Required := by
  refine collision 4 6 10 13 18 ?_
  decide +kernel

theorem step32297 : Forces 14 118 11 [1,3,0,9,8,10,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step60420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60421⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60422⟩, step60423⟩, step60424⟩, step60425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60426 : Forces 14 118 12 [1,3,0,9,8,0,6,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step60427 : Forces 14 118 12 [1,3,11,9,8,0,6,10,0,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c99062873103186),(2,p 0x6db54a4a04a4e4473143188),(2,p 0x1b55325281e318a)] ?_
  decide +kernel

theorem step60428 : Forces 14 118 12 [1,3,0,9,8,11,6,10,0,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step104172 : Forces 14 118 13 [1,3,0,9,8,0,6,10,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step104173 : Forces 14 118 13 [1,3,12,9,8,0,6,10,11,0,0,5,2] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step144172 : Forces 14 118 14 [1,3,0,9,8,12,6,10,11,0,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e34518828c2),(2,p 0x1b6ca524529024418820c2),(2,p 0x3652941c318818c2)] ?_
  decide +kernel

theorem step144173 : Forces 14 118 14 [1,3,13,9,8,12,6,10,11,0,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step144174 : Forces 14 118 14 [1,3,0,9,8,12,6,10,11,13,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad22c518828c2)] ?_
  decide +kernel

theorem step144175 : Forces 14 118 14 [1,3,0,9,8,12,6,10,11,0,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step104174 : Forces 14 118 13 [1,3,0,9,8,12,6,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step144172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144173⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144174⟩, step144175⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104175 : Forces 14 118 13 [1,3,0,9,8,0,6,10,11,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step104176 : Forces 14 118 13 [1,3,0,9,8,0,6,10,11,0,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step60429 : Forces 14 118 12 [1,3,0,9,8,0,6,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step104172 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104173⟩, True.intro⟩, True.intro⟩, step104174⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104175⟩, step104176⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104177 : Forces 14 118 13 [1,3,0,9,8,0,6,10,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step104178 : Forces 14 118 13 [1,3,12,9,8,0,6,10,0,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step144176 : Forces 14 118 14 [1,3,0,9,8,12,6,10,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144177 : Forces 14 118 14 [1,3,13,9,8,12,6,10,0,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step144178 : Forces 14 118 14 [1,3,0,9,8,12,6,10,13,11,0,5,2] [] Required := by
  refine collision 3 6 6 9 29 ?_
  decide +kernel

theorem step144179 : Forces 14 118 14 [1,3,0,9,8,12,6,10,0,11,13,5,2] [] Required := by
  refine collision 4 6 10 13 20 ?_
  decide +kernel

theorem step104179 : Forces 14 118 13 [1,3,0,9,8,12,6,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step144176 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144177⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144178⟩, True.intro⟩, step144179⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104180 : Forces 14 118 13 [1,3,0,9,8,0,6,10,12,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step104181 : Forces 14 118 13 [1,3,0,9,8,0,6,10,0,11,12,5,2] [] Required := by
  refine collision 3 5 10 12 17 ?_
  decide +kernel

theorem step60430 : Forces 14 118 12 [1,3,0,9,8,0,6,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step104177 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104178⟩, True.intro⟩, True.intro⟩, step104179⟩, True.intro⟩, True.intro⟩, step104180⟩, True.intro⟩, step104181⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60431 : Forces 14 118 12 [1,3,0,9,8,0,6,10,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step32298 : Forces 14 118 11 [1,3,0,9,8,0,6,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step60426 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60427⟩, True.intro⟩, True.intro⟩, step60428⟩, True.intro⟩, True.intro⟩, step60429⟩, step60430⟩, step60431⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60432 : Forces 14 118 12 [1,3,0,9,8,0,6,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e4c8314398834518828c2),(2,p 0x6db29492a4a0e447314318824418820c2),(2,p 0xd94a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step60433 : Forces 14 118 12 [1,3,11,9,8,0,6,0,10,0,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c99062873103186),(2,p 0x6db29492a4a0e4473143188),(2,p 0xd94a51321071e318a)] ?_
  decide +kernel

theorem step60434 : Forces 14 118 12 [1,3,0,9,8,11,6,0,10,0,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step60435 : Forces 14 118 12 [1,3,0,9,8,0,6,11,10,0,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step60436 : Forces 14 118 12 [1,3,0,9,8,0,6,0,10,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step104182 : Forces 14 118 13 [1,3,0,9,8,0,6,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e4c8314398834518828c2),(2,p 0x1b29492a4a0e447314318824418820c2),(2,p 0x14a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step104183 : Forces 14 118 13 [1,3,12,9,8,0,6,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step104184 : Forces 14 118 13 [1,3,0,9,8,12,6,0,10,0,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step104185 : Forces 14 118 13 [1,3,0,9,8,0,6,12,10,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step104186 : Forces 14 118 13 [1,3,0,9,8,0,6,0,10,12,11,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step60437 : Forces 14 118 12 [1,3,0,9,8,0,6,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step104182 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104183⟩, True.intro⟩, True.intro⟩, step104184⟩, True.intro⟩, step104185⟩, True.intro⟩, step104186⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32299 : Forces 14 118 11 [1,3,0,9,8,0,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step60432 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60433⟩, True.intro⟩, True.intro⟩, step60434⟩, True.intro⟩, step60435⟩, True.intro⟩, step60436⟩, step60437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60438 : Forces 14 118 12 [1,3,0,9,8,0,6,0,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e4c8314398834518828c2),(2,p 0x6cd5a8aaa4a0e447314318824418820c2),(2,p 0x6ad64d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step60439 : Forces 14 118 12 [1,3,11,9,8,0,6,0,0,10,0,5,2] [] Required := by
  refine priced 58 [(4,p 0xd9ab51b5ca41c99062873103186),(2,p 0x6cd5a8aaa4a0e4473143188),(2,p 0x6ad64d321071e318a)] ?_
  decide +kernel

theorem step60440 : Forces 14 118 12 [1,3,0,9,8,11,6,0,0,10,0,5,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step60441 : Forces 14 118 12 [1,3,0,9,8,0,6,11,0,10,0,5,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step60442 : Forces 14 118 12 [1,3,0,9,8,0,6,0,11,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0x366ad435692a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step104187 : Forces 14 118 13 [1,3,0,9,8,0,6,0,0,10,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdae520e4c8314398834518828c2),(2,p 0xaaa4a0e447314318824418820c2),(2,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step104188 : Forces 14 118 13 [1,3,12,9,8,0,6,0,0,10,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step104189 : Forces 14 118 13 [1,3,0,9,8,12,6,0,0,10,11,5,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step104190 : Forces 14 118 13 [1,3,0,9,8,0,6,12,0,10,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step104191 : Forces 14 118 13 [1,3,0,9,8,0,6,0,12,10,11,5,2] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step60443 : Forces 14 118 12 [1,3,0,9,8,0,6,0,0,10,11,5,2] [] Required := by
  refine splitGap ?_ step104187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104188⟩, True.intro⟩, True.intro⟩, step104189⟩, True.intro⟩, step104190⟩, step104191⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32300 : Forces 14 118 11 [1,3,0,9,8,0,6,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step60438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60439⟩, True.intro⟩, True.intro⟩, step60440⟩, True.intro⟩, step60441⟩, step60442⟩, True.intro⟩, step60443⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32301 : Forces 14 118 11 [1,3,0,9,8,0,6,0,0,0,10,5,2] [] Required := by
  refine collision 3 5 10 13 17 ?_
  decide +kernel

theorem step17434 : Forces 14 118 10 [1,3,0,9,8,0,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32296⟩, True.intro⟩, True.intro⟩, step32297⟩, True.intro⟩, step32298⟩, step32299⟩, step32300⟩, step32301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32302 : Forces 14 118 11 [1,3,0,0,8,9,6,0,0,0,0,5,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6dae520e250610828f34518828c2),(2,p 0x6db555250710830d24418820c2),(2,p 0x36aa699083891c318818c2)] ?_
  decide +kernel

theorem step32303 : Forces 14 118 11 [1,3,10,0,8,9,6,0,0,0,0,5,2] [] Required := by
  refine priced 1 [(1,p 0x5d54c84202108)] ?_
  decide +kernel

theorem step60444 : Forces 14 118 12 [1,3,0,10,8,9,6,0,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db6b948389418420a34518828c2),(2,p 0x1b6d554941c420c24418820c2),(2,p 0xdaa9a6420e1c318818c2)] ?_
  decide +kernel

theorem step60445 : Forces 14 118 12 [1,3,11,10,8,9,6,0,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step60446 : Forces 14 118 12 [1,3,0,10,8,9,6,11,0,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step104192 : Forces 14 118 13 [1,3,0,10,8,9,6,0,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step104193 : Forces 14 118 13 [1,3,12,10,8,9,6,0,11,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step104194 : Forces 14 118 13 [1,3,0,10,8,9,6,12,11,0,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step104195 : Forces 14 118 13 [1,3,0,10,8,9,6,0,11,12,0,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step104196 : Forces 14 118 13 [1,3,0,10,8,9,6,0,11,0,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step60447 : Forces 14 118 12 [1,3,0,10,8,9,6,0,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step104192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104194⟩, True.intro⟩, step104195⟩, step104196⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104197 : Forces 14 118 13 [1,3,0,10,8,9,6,0,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step104198 : Forces 14 118 13 [1,3,12,10,8,9,6,0,0,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step104199 : Forces 14 118 13 [1,3,0,10,8,9,6,12,0,11,0,5,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step104200 : Forces 14 118 13 [1,3,0,10,8,9,6,0,12,11,0,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step104201 : Forces 14 118 13 [1,3,0,10,8,9,6,0,0,11,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step60448 : Forces 14 118 12 [1,3,0,10,8,9,6,0,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step104197 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104198⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104199⟩, step104200⟩, True.intro⟩, step104201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60449 : Forces 14 118 12 [1,3,0,10,8,9,6,0,0,0,11,5,2] [] Required := by
  refine collision 3 5 10 13 18 ?_
  decide +kernel

theorem step32304 : Forces 14 118 11 [1,3,0,10,8,9,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step60444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60446⟩, step60447⟩, step60448⟩, step60449⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60450 : Forces 14 118 12 [1,3,0,0,8,9,6,10,0,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x36db65a50292712930f34518828c2),(2,p 0x1b6d5292812938d24418820c2),(2,p 0xdaa99294091c318818c2)] ?_
  decide +kernel

theorem step60451 : Forces 14 118 12 [1,3,11,0,8,9,6,10,0,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step104202 : Forces 14 118 13 [1,3,0,11,8,9,6,10,0,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c4a4c34518828c2),(2,p 0x6db54a4a04a4e24418820c2),(2,p 0x36aa64a501c318818c2)] ?_
  decide +kernel

theorem step104203 : Forces 14 118 13 [1,3,12,11,8,9,6,10,0,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step104204 : Forces 14 118 13 [1,3,0,11,8,9,6,10,12,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step104205 : Forces 14 118 13 [1,3,0,11,8,9,6,10,0,12,0,5,2] [] Required := by
  refine priced 10002 [(476,p 0xd9ab51b29281493894984a4a2c518828c2),(953,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step104206 : Forces 14 118 13 [1,3,0,11,8,9,6,10,0,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step60452 : Forces 14 118 12 [1,3,0,11,8,9,6,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step104202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104203⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104204⟩, step104205⟩, step104206⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104207 : Forces 14 118 13 [1,3,0,0,8,9,6,10,11,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a38f34518828c2),(2,p 0x6db294914a40d24418820c2),(2,p 0xd94a5091c318818c2)] ?_
  decide +kernel

theorem step104208 : Forces 14 118 13 [1,3,12,0,8,9,6,10,11,0,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step104209 : Forces 14 118 13 [1,3,0,12,8,9,6,10,11,0,0,5,2] [] Required := by
  refine priced 10000 [(833,p 0x36d98a48a520528e2c518828c2),(834,p 0xdae52921c318818c2)] ?_
  decide +kernel

theorem step104210 : Forces 14 118 13 [1,3,0,0,8,9,6,10,11,12,0,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step104211 : Forces 14 118 13 [1,3,0,0,8,9,6,10,11,0,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step60453 : Forces 14 118 12 [1,3,0,0,8,9,6,10,11,0,0,5,2] [] Required := by
  refine splitGap ?_ step104207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104208⟩, step104209⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104210⟩, step104211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104212 : Forces 14 118 13 [1,3,0,0,8,9,6,10,0,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step104213 : Forces 14 118 13 [1,3,12,0,8,9,6,10,0,11,0,5,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step144180 : Forces 14 118 14 [1,3,0,12,8,9,6,10,0,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144181 : Forces 14 118 14 [1,3,13,12,8,9,6,10,0,11,0,5,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step144182 : Forces 14 118 14 [1,3,0,12,8,9,6,10,13,11,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step144183 : Forces 14 118 14 [1,3,0,12,8,9,6,10,0,11,13,5,2] [] Required := by
  refine collision 3 5 10 13 20 ?_
  decide +kernel

theorem step104214 : Forces 14 118 13 [1,3,0,12,8,9,6,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step144180 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144181⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144182⟩, True.intro⟩, step144183⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104215 : Forces 14 118 13 [1,3,0,0,8,9,6,10,12,11,0,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step104216 : Forces 14 118 13 [1,3,0,0,8,9,6,10,0,11,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step60454 : Forces 14 118 12 [1,3,0,0,8,9,6,10,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step104212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104213⟩, step104214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104215⟩, True.intro⟩, step104216⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60455 : Forces 14 118 12 [1,3,0,0,8,9,6,10,0,0,11,5,2] [] Required := by
  refine collision 6 8 10 12 16 ?_
  decide +kernel

theorem step32305 : Forces 14 118 11 [1,3,0,0,8,9,6,10,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step60450 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60451⟩, step60452⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60453⟩, step60454⟩, step60455⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60456 : Forces 14 118 12 [1,3,0,0,8,9,6,0,10,0,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step60457 : Forces 14 118 12 [1,3,11,0,8,9,6,0,10,0,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step104217 : Forces 14 118 13 [1,3,0,11,8,9,6,0,10,0,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b6cd524b948389418420a34518828c2),(2,p 0xdb6529254941c420c24418820c2),(2,p 0x1b294a26420e1c318818c2)] ?_
  decide +kernel

theorem step104218 : Forces 14 118 13 [1,3,12,11,8,9,6,0,10,0,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step104219 : Forces 14 118 13 [1,3,0,11,8,9,6,12,10,0,0,5,2] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step104220 : Forces 14 118 13 [1,3,0,11,8,9,6,0,10,12,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step104221 : Forces 14 118 13 [1,3,0,11,8,9,6,0,10,0,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step60458 : Forces 14 118 12 [1,3,0,11,8,9,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step104217 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104218⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104219⟩, True.intro⟩, step104220⟩, step104221⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60459 : Forces 14 118 12 [1,3,0,0,8,9,6,11,10,0,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step104222 : Forces 14 118 13 [1,3,0,0,8,9,6,0,10,11,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step104223 : Forces 14 118 13 [1,3,12,0,8,9,6,0,10,11,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step104224 : Forces 14 118 13 [1,3,0,12,8,9,6,0,10,11,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step144184 : Forces 14 118 14 [1,3,0,0,8,9,6,12,10,11,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad4356916b40f34518828c2),(2,p 0xd9ab50d24418820c2),(2,p 0x1ab5891c318818c2)] ?_
  decide +kernel

theorem step144185 : Forces 14 118 14 [1,3,13,0,8,9,6,12,10,11,0,5,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step144186 : Forces 14 118 14 [1,3,0,13,8,9,6,12,10,11,0,5,2] [] Required := by
  refine collision 3 5 8 10 21 ?_
  decide +kernel

theorem step144187 : Forces 14 118 14 [1,3,0,0,8,9,6,12,10,11,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step104225 : Forces 14 118 13 [1,3,0,0,8,9,6,12,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step144184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144185⟩, step144186⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144187⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104226 : Forces 14 118 13 [1,3,0,0,8,9,6,0,10,11,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step60460 : Forces 14 118 12 [1,3,0,0,8,9,6,0,10,11,0,5,2] [] Required := by
  refine splitGap ?_ step104222 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104223⟩, step104224⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104225⟩, True.intro⟩, True.intro⟩, step104226⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104227 : Forces 14 118 13 [1,3,0,0,8,9,6,0,10,0,11,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step104228 : Forces 14 118 13 [1,3,12,0,8,9,6,0,10,0,11,5,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step144188 : Forces 14 118 14 [1,3,0,12,8,9,6,0,10,0,11,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step144189 : Forces 14 118 14 [1,3,13,12,8,9,6,0,10,0,11,5,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step144190 : Forces 14 118 14 [1,3,0,12,8,9,6,13,10,0,11,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step144191 : Forces 14 118 14 [1,3,0,12,8,9,6,0,10,13,11,5,2] [] Required := by
  refine collision 3 6 9 12 29 ?_
  decide +kernel

theorem step104229 : Forces 14 118 13 [1,3,0,12,8,9,6,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step144188 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144189⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144190⟩, True.intro⟩, step144191⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104230 : Forces 14 118 13 [1,3,0,0,8,9,6,12,10,0,11,5,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step104231 : Forces 14 118 13 [1,3,0,0,8,9,6,0,10,12,11,5,2] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step60461 : Forces 14 118 12 [1,3,0,0,8,9,6,0,10,0,11,5,2] [] Required := by
  refine splitGap ?_ step104227 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104228⟩, step104229⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104230⟩, True.intro⟩, step104231⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32306 : Forces 14 118 11 [1,3,0,0,8,9,6,0,10,0,0,5,2] [] Required := by
  refine splitGap ?_ step60456 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60457⟩, step60458⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60459⟩, True.intro⟩, step60460⟩, step60461⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60462 : Forces 14 118 12 [1,3,0,0,8,9,6,0,0,10,0,5,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8dae520e250610828f34518828c2),(2,p 0x366ad4555250710830d24418820c2),(2,p 0x356b2699083891c318818c2)] ?_
  decide +kernel

theorem step60463 : Forces 14 118 12 [1,3,11,0,8,9,6,0,0,10,0,5,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step104232 : Forces 14 118 13 [1,3,0,11,8,9,6,0,0,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x1b356a36b948389418420a34518828c2),(2,p 0xd9ab51554941c420c24418820c2),(2,p 0xd5ac9a6420e1c318818c2)] ?_
  decide +kernel

theorem step104233 : Forces 14 118 13 [1,3,12,11,8,9,6,0,0,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step144192 : Forces 14 118 14 [1,3,0,11,8,9,6,12,0,10,0,5,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step144193 : Forces 14 118 14 [1,3,13,11,8,9,6,12,0,10,0,5,2] [] Required := by
  refine collision 1 4 5 8 27 ?_
  decide +kernel

theorem step144194 : Forces 14 118 14 [1,3,0,11,8,9,6,12,13,10,0,5,2] [] Required := by
  refine collision 4 7 8 10 23 ?_
  decide +kernel

theorem step144195 : Forces 14 118 14 [1,3,0,11,8,9,6,12,0,10,13,5,2] [] Required := by
  refine collision 6 8 10 12 18 ?_
  decide +kernel

theorem step104234 : Forces 14 118 13 [1,3,0,11,8,9,6,12,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step144192 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step144193⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step144194⟩, True.intro⟩, step144195⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104235 : Forces 14 118 13 [1,3,0,11,8,9,6,0,12,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step104236 : Forces 14 118 13 [1,3,0,11,8,9,6,0,0,10,12,5,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step60464 : Forces 14 118 12 [1,3,0,11,8,9,6,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step104232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104233⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104234⟩, step104235⟩, True.intro⟩, step104236⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60465 : Forces 14 118 12 [1,3,0,0,8,9,6,11,0,10,0,5,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step104237 : Forces 14 118 13 [1,3,0,0,8,9,6,0,11,10,0,5,2] [12] Required := by
  refine priced 58 [(4,p 0x366ad435692e520e250610828f34518828c2),(2,p 0xd9ab515250710830d24418820c2),(2,p 0xd5ac99083891c318818c2)] ?_
  decide +kernel

theorem step104238 : Forces 14 118 13 [1,3,12,0,8,9,6,0,11,10,0,5,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step104239 : Forces 14 118 13 [1,3,0,12,8,9,6,0,11,10,0,5,2] [] Required := by
  refine priced 9 [(1,p 0xd9ab50d5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step104240 : Forces 14 118 13 [1,3,0,0,8,9,6,12,11,10,0,5,2] [] Required := by
  refine collision 4 7 7 9 23 ?_
  decide +kernel

theorem step104241 : Forces 14 118 13 [1,3,0,0,8,9,6,0,11,10,12,5,2] [] Required := by
  refine collision 4 6 10 12 17 ?_
  decide +kernel

theorem step60466 : Forces 14 118 12 [1,3,0,0,8,9,6,0,11,10,0,5,2] [] Required := by
  refine splitGap ?_ step104237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104238⟩, step104239⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104240⟩, True.intro⟩, True.intro⟩, step104241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60467 : Forces 14 118 12 [1,3,0,0,8,9,6,0,0,10,11,5,2] [] Required := by
  refine priced 3 [(1,p 0x2a990838d1c318818c2)] ?_
  decide +kernel

theorem step32307 : Forces 14 118 11 [1,3,0,0,8,9,6,0,0,10,0,5,2] [] Required := by
  refine splitGap ?_ step60462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step60463⟩, step60464⟩, True.intro⟩, True.intro⟩, True.intro⟩, step60465⟩, step60466⟩, True.intro⟩, step60467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32308 : Forces 14 118 11 [1,3,0,0,8,9,6,0,0,0,10,5,2] [] Required := by
  refine collision 4 6 10 13 17 ?_
  decide +kernel

theorem step17435 : Forces 14 118 10 [1,3,0,0,8,9,6,0,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step32302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32303⟩, step32304⟩, True.intro⟩, True.intro⟩, True.intro⟩, step32305⟩, step32306⟩, step32307⟩, step32308⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
