import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28865 : Forces 14 118 11 [1,3,0,0,9,0,5,7,0,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step28866 : Forces 14 118 11 [1,3,10,0,9,0,5,7,0,0,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0x6db5ca4a0524e44831468a41852082902),(417,p 0x6d75494a04a4e44731458841842082102),(417,p 0x32a9294863182108),(1666,p 0x175494a4318c)] ?_
  decide +kernel

theorem step53265 : Forces 14 118 12 [1,3,0,10,9,0,5,7,0,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step53266 : Forces 14 118 12 [1,3,11,10,9,0,5,7,0,0,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x6db6ca4a0524e4c83143988),(715,p 0x36caa4a50252722398a)] ?_
  decide +kernel

theorem step53267 : Forces 14 118 12 [1,3,0,10,9,11,5,7,0,0,0,6,2] [] Required := by
  refine priced 10002 [(476,p 0x1b6d729281493894984a4a2c518828c2),(953,p 0x6db54a4a04a4e24418820c2),(952,p 0xb5ac4a52)] ?_
  decide +kernel

theorem step135940 : Forces 14 118 14 [1,3,0,10,9,0,5,7,11,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step135941 : Forces 14 118 14 [1,3,13,10,9,0,5,7,11,0,0,6,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step135942 : Forces 14 118 14 [1,3,0,10,9,13,5,7,11,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step135943 : Forces 14 118 14 [1,3,0,10,9,0,5,7,11,13,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a45ad04c831439882c518828c2),(278,p 0x366ad44c831439882c518828c2)] ?_
  decide +kernel

theorem step135944 : Forces 14 118 14 [1,3,0,10,9,0,5,7,11,0,13,6,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step92695 : Forces 14 118 13 [1,3,0,10,9,0,5,7,11,0,0,6,2] [] Required := by
  refine splitGap ?_ step135940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135941⟩, True.intro⟩, True.intro⟩, step135942⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135943⟩, step135944⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53268 : Forces 14 118 12 [1,3,0,10,9,0,5,7,11,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step92695
  decide +kernel

theorem step135945 : Forces 14 118 14 [1,3,0,10,9,0,5,7,0,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step135946 : Forces 14 118 14 [1,3,13,10,9,0,5,7,0,11,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step135947 : Forces 14 118 14 [1,3,0,10,9,13,5,7,0,11,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8b94940a49c4a4c2c518828c2),(1,p 0x6cd5a8b94940a49c4a4c2c418820c2)] ?_
  decide +kernel

theorem step135948 : Forces 14 118 14 [1,3,0,10,9,0,5,7,13,11,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a45ad04c831439882c518828c2),(278,p 0x366ad44c831439882c518828c2)] ?_
  decide +kernel

theorem step135949 : Forces 14 118 14 [1,3,0,10,9,0,5,7,0,11,13,6,2] [] Required := by
  refine collision 3 5 10 12 19 ?_
  decide +kernel

theorem step92696 : Forces 14 118 13 [1,3,0,10,9,0,5,7,0,11,0,6,2] [] Required := by
  refine splitGap ?_ step135945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135946⟩, True.intro⟩, True.intro⟩, step135947⟩, True.intro⟩, True.intro⟩, step135948⟩, True.intro⟩, step135949⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53269 : Forces 14 118 12 [1,3,0,10,9,0,5,7,0,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step92696
  decide +kernel

theorem step53270 : Forces 14 118 12 [1,3,0,10,9,0,5,7,0,0,11,6,2] [] Required := by
  refine collision 3 5 10 13 19 ?_
  decide +kernel

theorem step28867 : Forces 14 118 11 [1,3,0,10,9,0,5,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step53265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53266⟩, True.intro⟩, True.intro⟩, step53267⟩, True.intro⟩, True.intro⟩, step53268⟩, step53269⟩, step53270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28868 : Forces 14 118 11 [1,3,0,0,9,10,5,7,0,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x36daa5250252712930d24418820c2)] ?_
  decide +kernel

theorem step53271 : Forces 14 118 12 [1,3,0,0,9,0,5,7,10,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step53272 : Forces 14 118 12 [1,3,11,0,9,0,5,7,10,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5063182108)] ?_
  decide +kernel

theorem step135950 : Forces 14 118 14 [1,3,0,11,9,0,5,7,10,0,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step135951 : Forces 14 118 14 [1,3,13,11,9,0,5,7,10,0,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step135952 : Forces 14 118 14 [1,3,0,11,9,13,5,7,10,0,0,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step135953 : Forces 14 118 14 [1,3,0,11,9,0,5,7,10,13,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a45ad04c831439882c518828c2),(278,p 0x366ad44c831439882c518828c2)] ?_
  decide +kernel

theorem step162470 : Forces 14 118 15 [1,3,0,11,9,0,5,7,10,0,13,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162471 : Forces 14 118 15 [1,3,14,11,9,0,5,7,10,0,13,6,2] [] Required := by
  refine collision 1 3 7 9 17 ?_
  decide +kernel

theorem step162472 : Forces 14 118 15 [1,3,0,11,9,14,5,7,10,0,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step162473 : Forces 14 118 15 [1,3,0,11,9,0,5,7,10,14,13,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step135954 : Forces 14 118 14 [1,3,0,11,9,0,5,7,10,0,13,6,2] [] Required := by
  refine splitGap ?_ step162470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162471⟩, True.intro⟩, True.intro⟩, step162472⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92697 : Forces 14 118 13 [1,3,0,11,9,0,5,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step135950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135951⟩, True.intro⟩, True.intro⟩, step135952⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135953⟩, step135954⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53273 : Forces 14 118 12 [1,3,0,11,9,0,5,7,10,0,0,6,2] [] Required := by
  refine advance 6 8 ?_ step92697
  decide +kernel

theorem step53274 : Forces 14 118 12 [1,3,0,0,9,11,5,7,10,0,0,6,2] [] Required := by
  refine priced 10006 [(417,p 0x36d9aa48d520628e294614a2933c718838c2),(1250,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step135955 : Forces 14 118 14 [1,3,0,0,9,0,5,7,10,11,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step135956 : Forces 14 118 14 [1,3,13,0,9,0,5,7,10,11,0,6,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step135957 : Forces 14 118 14 [1,3,0,13,9,0,5,7,10,11,0,6,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step135958 : Forces 14 118 14 [1,3,0,0,9,13,5,7,10,11,0,6,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step135959 : Forces 14 118 14 [1,3,0,0,9,0,5,7,10,11,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step92698 : Forces 14 118 13 [1,3,0,0,9,0,5,7,10,11,0,6,2] [] Required := by
  refine splitGap ?_ step135955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135956⟩, step135957⟩, True.intro⟩, step135958⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53275 : Forces 14 118 12 [1,3,0,0,9,0,5,7,10,11,0,6,2] [] Required := by
  refine advance 6 8 ?_ step92698
  decide +kernel

theorem step53276 : Forces 14 118 12 [1,3,0,0,9,0,5,7,10,0,11,6,2] [] Required := by
  refine collision 7 9 10 12 17 ?_
  decide +kernel

theorem step28869 : Forces 14 118 11 [1,3,0,0,9,0,5,7,10,0,0,6,2] [] Required := by
  refine splitGap ?_ step53271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53272⟩, step53273⟩, True.intro⟩, step53274⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53275⟩, step53276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53277 : Forces 14 118 12 [1,3,0,0,9,0,5,7,0,10,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step53278 : Forces 14 118 12 [1,3,11,0,9,0,5,7,0,10,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1294863182108)] ?_
  decide +kernel

theorem step135960 : Forces 14 118 14 [1,3,0,11,9,0,5,7,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step135961 : Forces 14 118 14 [1,3,13,11,9,0,5,7,0,10,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a04a4e4473143188)] ?_
  decide +kernel

theorem step135962 : Forces 14 118 14 [1,3,0,11,9,13,5,7,0,10,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8b94940a49c4a4c2c518828c2),(1,p 0x6cd5a8b94940a49c4a4c2c418820c2)] ?_
  decide +kernel

theorem step135963 : Forces 14 118 14 [1,3,0,11,9,0,5,7,13,10,0,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step162474 : Forces 14 118 15 [1,3,0,11,9,0,5,7,0,10,13,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162475 : Forces 14 118 15 [1,3,14,11,9,0,5,7,0,10,13,6,2] [] Required := by
  refine collision 0 4 9 12 29 ?_
  decide +kernel

theorem step162476 : Forces 14 118 15 [1,3,0,11,9,14,5,7,0,10,13,6,2] [] Required := by
  refine collision 5 7 10 12 19 ?_
  decide +kernel

theorem step162477 : Forces 14 118 15 [1,3,0,11,9,0,5,7,14,10,13,6,2] [] Required := by
  refine collision 7 9 10 13 21 ?_
  decide +kernel

theorem step135964 : Forces 14 118 14 [1,3,0,11,9,0,5,7,0,10,13,6,2] [] Required := by
  refine splitGap ?_ step162474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162475⟩, True.intro⟩, True.intro⟩, step162476⟩, True.intro⟩, True.intro⟩, step162477⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92699 : Forces 14 118 13 [1,3,0,11,9,0,5,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step135960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135961⟩, True.intro⟩, True.intro⟩, step135962⟩, True.intro⟩, True.intro⟩, step135963⟩, True.intro⟩, step135964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53279 : Forces 14 118 12 [1,3,0,11,9,0,5,7,0,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step92699
  decide +kernel

theorem step135965 : Forces 14 118 14 [1,3,0,0,9,11,5,7,0,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a365a50292712930f34518828c2),(2,p 0xd9ab515292812938d24418820c2),(2,p 0xd5ac99294091c318818c2)] ?_
  decide +kernel

theorem step135966 : Forces 14 118 14 [1,3,13,0,9,11,5,7,0,10,0,6,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step135967 : Forces 14 118 14 [1,3,0,13,9,11,5,7,0,10,0,6,2] [] Required := by
  refine priced 16 [(1,p 0x6cd5a8b94940a49c4a4c2c518828c2),(1,p 0x6cd5a8b94940a49c4a4c2c418820c2)] ?_
  decide +kernel

theorem step135968 : Forces 14 118 14 [1,3,0,0,9,11,5,7,13,10,0,6,2] [] Required := by
  refine collision 5 8 8 10 23 ?_
  decide +kernel

theorem step135969 : Forces 14 118 14 [1,3,0,0,9,11,5,7,0,10,13,6,2] [] Required := by
  refine collision 5 8 9 11 23 ?_
  decide +kernel

theorem step92700 : Forces 14 118 13 [1,3,0,0,9,11,5,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step135965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135966⟩, step135967⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135968⟩, True.intro⟩, step135969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53280 : Forces 14 118 12 [1,3,0,0,9,11,5,7,0,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step92700
  decide +kernel

theorem step135970 : Forces 14 118 14 [1,3,0,0,9,0,5,7,11,10,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step162478 : Forces 14 118 15 [1,3,13,0,9,0,5,7,11,10,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step162479 : Forces 14 118 15 [1,3,13,14,9,0,5,7,11,10,0,6,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step162480 : Forces 14 118 15 [1,3,13,0,9,14,5,7,11,10,0,6,2] [] Required := by
  refine collision 4 7 7 10 28 ?_
  decide +kernel

theorem step162481 : Forces 14 118 15 [1,3,13,0,9,0,5,7,11,10,14,6,2] [] Required := by
  refine priced 9 [(1,p 0x4c831468a41852082902),(1,p 0x318c)] ?_
  decide +kernel

theorem step135971 : Forces 14 118 14 [1,3,13,0,9,0,5,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step162478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step162479⟩, True.intro⟩, step162480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135972 : Forces 14 118 14 [1,3,0,13,9,0,5,7,11,10,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a45ad04c831439882c518828c2),(278,p 0x366ad44c831439882c518828c2)] ?_
  decide +kernel

theorem step135973 : Forces 14 118 14 [1,3,0,0,9,13,5,7,11,10,0,6,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step135974 : Forces 14 118 14 [1,3,0,0,9,0,5,7,11,10,13,6,2] [] Required := by
  refine collision 8 10 10 13 21 ?_
  decide +kernel

theorem step92701 : Forces 14 118 13 [1,3,0,0,9,0,5,7,11,10,0,6,2] [] Required := by
  refine splitGap ?_ step135970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135971⟩, step135972⟩, True.intro⟩, step135973⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53281 : Forces 14 118 12 [1,3,0,0,9,0,5,7,11,10,0,6,2] [] Required := by
  refine advance 6 8 ?_ step92701
  decide +kernel

theorem step135975 : Forces 14 118 14 [1,3,0,0,9,0,5,7,0,10,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step135976 : Forces 14 118 14 [1,3,13,0,9,0,5,7,0,10,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step162482 : Forces 14 118 15 [1,3,0,13,9,0,5,7,0,10,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162483 : Forces 14 118 15 [1,3,14,13,9,0,5,7,0,10,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162484 : Forces 14 118 15 [1,3,0,13,9,14,5,7,0,10,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step162485 : Forces 14 118 15 [1,3,0,13,9,0,5,7,14,10,11,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step135977 : Forces 14 118 14 [1,3,0,13,9,0,5,7,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step162482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162483⟩, True.intro⟩, True.intro⟩, step162484⟩, True.intro⟩, True.intro⟩, step162485⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135978 : Forces 14 118 14 [1,3,0,0,9,13,5,7,0,10,11,6,2] [] Required := by
  refine collision 4 7 9 12 27 ?_
  decide +kernel

theorem step135979 : Forces 14 118 14 [1,3,0,0,9,0,5,7,13,10,11,6,2] [] Required := by
  refine priced 10000 [(798,p 0x990628f2c518828c2),(94,p 0x88e628d24418820c2),(235,p 0x88e628b24418820c2),(141,p 0x88e62891c318818c2),(47,p 0x78c62891c318818c2),(93,p 0xe63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step92702 : Forces 14 118 13 [1,3,0,0,9,0,5,7,0,10,11,6,2] [] Required := by
  refine splitGap ?_ step135975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135976⟩, step135977⟩, True.intro⟩, step135978⟩, True.intro⟩, True.intro⟩, step135979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53282 : Forces 14 118 12 [1,3,0,0,9,0,5,7,0,10,11,6,2] [] Required := by
  refine advance 6 8 ?_ step92702
  decide +kernel

theorem step28870 : Forces 14 118 11 [1,3,0,0,9,0,5,7,0,10,0,6,2] [] Required := by
  refine splitGap ?_ step53277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53278⟩, step53279⟩, True.intro⟩, step53280⟩, True.intro⟩, True.intro⟩, step53281⟩, True.intro⟩, step53282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53283 : Forces 14 118 12 [1,3,0,0,9,0,5,7,0,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x36d96940a49c990628f34518828c2),(2,p 0x36a94940949c88e628d24418820c2),(2,p 0x154c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step53284 : Forces 14 118 12 [1,3,11,0,9,0,5,7,0,0,10,6,2] [] Required := by
  refine priced 2 [(1,p 0x2a99294063182108),(1,p 0x14a5063182108)] ?_
  decide +kernel

theorem step135980 : Forces 14 118 14 [1,3,0,11,9,0,5,7,0,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step135981 : Forces 14 118 14 [1,3,13,11,9,0,5,7,0,0,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step135982 : Forces 14 118 14 [1,3,0,11,9,13,5,7,0,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step135983 : Forces 14 118 14 [1,3,0,11,9,0,5,7,13,0,10,6,2] [] Required := by
  refine collision 3 5 7 9 20 ?_
  decide +kernel

theorem step162486 : Forces 14 118 15 [1,3,0,11,9,0,5,7,0,13,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162487 : Forces 14 118 15 [1,3,14,11,9,0,5,7,0,13,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step162488 : Forces 14 118 15 [1,3,0,11,9,14,5,7,0,13,10,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step174421 : Forces 14 118 16 [1,3,0,11,9,0,5,7,14,13,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step174422 : Forces 14 118 16 [1,3,15,11,9,0,5,7,14,13,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step174423 : Forces 14 118 16 [1,3,0,11,9,15,5,7,14,13,10,6,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step162489 : Forces 14 118 15 [1,3,0,11,9,0,5,7,14,13,10,6,2] [] Required := by
  refine splitGap ?_ step174421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174422⟩, True.intro⟩, True.intro⟩, step174423⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135984 : Forces 14 118 14 [1,3,0,11,9,0,5,7,0,13,10,6,2] [] Required := by
  refine splitGap ?_ step162486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162487⟩, True.intro⟩, True.intro⟩, step162488⟩, True.intro⟩, True.intro⟩, step162489⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step92703 : Forces 14 118 13 [1,3,0,11,9,0,5,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step135980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135981⟩, True.intro⟩, True.intro⟩, step135982⟩, True.intro⟩, True.intro⟩, step135983⟩, step135984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53285 : Forces 14 118 12 [1,3,0,11,9,0,5,7,0,0,10,6,2] [] Required := by
  refine advance 6 8 ?_ step92703
  decide +kernel

theorem step53286 : Forces 14 118 12 [1,3,0,0,9,11,5,7,0,0,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step53287 : Forces 14 118 12 [1,3,0,0,9,0,5,7,11,0,10,6,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step135985 : Forces 14 118 14 [1,3,0,0,9,0,5,7,0,11,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step135986 : Forces 14 118 14 [1,3,13,0,9,0,5,7,0,11,10,6,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step162490 : Forces 14 118 15 [1,3,0,13,9,0,5,7,0,11,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162491 : Forces 14 118 15 [1,3,14,13,9,0,5,7,0,11,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step174424 : Forces 14 118 16 [1,3,0,13,9,14,5,7,0,11,10,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd96940a49c4a4c34518828c2),(2,p 0x54a4a04a4e24418820c2),(2,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step174425 : Forces 14 118 16 [1,3,15,13,9,14,5,7,0,11,10,6,2] [] Required := by
  refine collision 1 3 10 13 18 ?_
  decide +kernel

theorem step174426 : Forces 14 118 16 [1,3,0,13,9,14,5,7,15,11,10,6,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step162492 : Forces 14 118 15 [1,3,0,13,9,14,5,7,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step174424 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174425⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162493 : Forces 14 118 15 [1,3,0,13,9,0,5,7,14,11,10,6,2] [] Required := by
  refine collision 7 9 9 11 21 ?_
  decide +kernel

theorem step135987 : Forces 14 118 14 [1,3,0,13,9,0,5,7,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step162490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162491⟩, True.intro⟩, True.intro⟩, step162492⟩, True.intro⟩, True.intro⟩, step162493⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135988 : Forces 14 118 14 [1,3,0,0,9,13,5,7,0,11,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step135989 : Forces 14 118 14 [1,3,0,0,9,0,5,7,13,11,10,6,2] [] Required := by
  refine priced 10000 [(798,p 0x990628f2c518828c2),(94,p 0x88e628d24418820c2),(235,p 0x88e628b24418820c2),(141,p 0x88e62891c318818c2),(47,p 0x78c62891c318818c2),(93,p 0xe63091c318818c2),(47,p 0x318c)] ?_
  decide +kernel

theorem step92704 : Forces 14 118 13 [1,3,0,0,9,0,5,7,0,11,10,6,2] [] Required := by
  refine splitGap ?_ step135985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135986⟩, step135987⟩, True.intro⟩, step135988⟩, True.intro⟩, True.intro⟩, step135989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53288 : Forces 14 118 12 [1,3,0,0,9,0,5,7,0,11,10,6,2] [] Required := by
  refine advance 6 8 ?_ step92704
  decide +kernel

theorem step28871 : Forces 14 118 11 [1,3,0,0,9,0,5,7,0,0,10,6,2] [] Required := by
  refine splitGap ?_ step53283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53284⟩, step53285⟩, True.intro⟩, step53286⟩, True.intro⟩, True.intro⟩, step53287⟩, step53288⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15381 : Forces 14 118 10 [1,3,0,0,9,0,5,7,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step28865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28866⟩, step28867⟩, True.intro⟩, step28868⟩, True.intro⟩, True.intro⟩, step28869⟩, step28870⟩, step28871⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15382 : Forces 14 118 10 [1,3,0,0,0,9,5,7,0,0,0,6,2] [] Required := by
  refine priced 6 [(1,p 0xdb6a94940949c4a4c44d24418820c2)] ?_
  decide +kernel

theorem step28872 : Forces 14 118 11 [1,3,0,0,0,0,5,7,9,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d4814a39344f34518828c2),(2,p 0x6db294914a4113cd24418820c2),(2,p 0xd94a50f3491c318818c2)] ?_
  decide +kernel

theorem step28873 : Forces 14 118 11 [1,3,10,0,0,0,5,7,9,0,0,6,2] [] Required := by
  refine priced 10001 [(667,p 0x1b5ca52479a58841842082102),(666,p 0x1b5ca52479658841842082102),(667,p 0x1b54a5247962108),(2000,p 0x1754a5247962108),(667,p 0x5ca5287962108)] ?_
  decide +kernel

theorem step53289 : Forces 14 118 12 [1,3,0,10,0,0,5,7,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step53290 : Forces 14 118 12 [1,3,11,10,0,0,5,7,9,0,0,6,2] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step53291 : Forces 14 118 12 [1,3,0,10,11,0,5,7,9,0,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step53292 : Forces 14 118 12 [1,3,0,10,0,11,5,7,9,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step53293 : Forces 14 118 12 [1,3,0,10,0,0,5,7,9,11,0,6,2] [] Required := by
  refine priced 10001 [(684,p 0x1b356a1ab48b5a09a239482c518828c2),(85,p 0xd9ab50b5a49a239482c518828c2),(257,p 0x6cd5a899e314824418820c2),(256,p 0x6cb5a889e294824418820c2)] ?_
  decide +kernel

theorem step135990 : Forces 14 118 14 [1,3,0,10,0,0,5,7,9,0,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a40a51c9a2394834518828c2),(2,p 0xd94a48a52089e314824418820c2),(2,p 0x294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step135991 : Forces 14 118 14 [1,3,13,10,0,0,5,7,9,0,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step162494 : Forces 14 118 15 [1,3,0,10,13,0,5,7,9,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step162495 : Forces 14 118 15 [1,3,14,10,13,0,5,7,9,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162496 : Forces 14 118 15 [1,3,0,10,13,14,5,7,9,0,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step162497 : Forces 14 118 15 [1,3,0,10,13,0,5,7,9,14,11,6,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step135992 : Forces 14 118 14 [1,3,0,10,13,0,5,7,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step162494 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162495⟩, True.intro⟩, True.intro⟩, step162496⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162498 : Forces 14 118 15 [1,3,0,10,0,13,5,7,9,0,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step162499 : Forces 14 118 15 [1,3,14,10,0,13,5,7,9,0,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step174427 : Forces 14 118 16 [1,3,0,10,14,13,5,7,9,0,11,6,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e34518828c2),(2,p 0x6ca524529024418820c2),(2,p 0x52941c318818c2)] ?_
  decide +kernel

theorem step174428 : Forces 14 118 16 [1,3,15,10,14,13,5,7,9,0,11,6,2] [] Required := by
  refine collision 0 3 10 13 19 ?_
  decide +kernel

theorem step174429 : Forces 14 118 16 [1,3,0,10,14,13,5,7,9,15,11,6,2] [] Required := by
  refine collision 5 9 9 13 34 ?_
  decide +kernel

theorem step162500 : Forces 14 118 15 [1,3,0,10,14,13,5,7,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step174427 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step174428⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step174429⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step162501 : Forces 14 118 15 [1,3,0,10,0,13,5,7,9,14,11,6,2] [] Required := by
  refine collision 5 8 9 11 25 ?_
  decide +kernel

theorem step135993 : Forces 14 118 14 [1,3,0,10,0,13,5,7,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step162498 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162499⟩, True.intro⟩, step162500⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162501⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135994 : Forces 14 118 14 [1,3,0,10,0,0,5,7,9,13,11,6,2] [] Required := by
  refine priced 58 [(4,p 0x9a2394834518828c2),(2,p 0x89e314824418820c2),(2,p 0x1e314a1c318818c2)] ?_
  decide +kernel

theorem step92705 : Forces 14 118 13 [1,3,0,10,0,0,5,7,9,0,11,6,2] [] Required := by
  refine splitGap ?_ step135990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135991⟩, True.intro⟩, step135992⟩, step135993⟩, True.intro⟩, True.intro⟩, True.intro⟩, step135994⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53294 : Forces 14 118 12 [1,3,0,10,0,0,5,7,9,0,11,6,2] [] Required := by
  refine advance 6 8 ?_ step92705
  decide +kernel

theorem step28874 : Forces 14 118 11 [1,3,0,10,0,0,5,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step53289 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53290⟩, True.intro⟩, step53291⟩, step53292⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53293⟩, step53294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53295 : Forces 14 118 12 [1,3,0,0,10,0,5,7,9,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step53296 : Forces 14 118 12 [1,3,11,0,10,0,5,7,9,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0xb94a5063182108)] ?_
  decide +kernel

theorem step53297 : Forces 14 118 12 [1,3,0,11,10,0,5,7,9,0,0,6,2] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step53298 : Forces 14 118 12 [1,3,0,0,10,11,5,7,9,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step53299 : Forces 14 118 12 [1,3,0,0,10,0,5,7,9,11,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0x366ad4356918b40b59ca92628f2c518828c2),(527,p 0xd9ab50b5a4990628d2c518828c2),(526,p 0x18c6)] ?_
  decide +kernel

theorem step53300 : Forces 14 118 12 [1,3,0,0,10,0,5,7,9,0,11,6,2] [] Required := by
  refine priced 10004 [(667,p 0x1b354918a40b51c99262912c518828c2),(1333,p 0x294a0e630b1c318818c2)] ?_
  decide +kernel

theorem step28875 : Forces 14 118 11 [1,3,0,0,10,0,5,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step53295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53296⟩, step53297⟩, True.intro⟩, step53298⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53299⟩, step53300⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28876 : Forces 14 118 11 [1,3,0,0,0,10,5,7,9,0,0,6,2] [] Required := by
  refine priced 10002 [(1111,p 0x1b6cb524529044d24418820c2),(556,p 0x1b5ca524529044d24418820c2)] ?_
  decide +kernel

theorem step28877 : Forces 14 118 11 [1,3,0,0,0,0,5,7,9,10,0,6,2] [] Required := by
  refine priced 10000 [(417,p 0x366ad4356916b4154cf2c518828c2),(416,p 0x366ad4356916b41344d2c518828c2),(417,p 0xd96b5113cb24418820c2)] ?_
  decide +kernel

theorem step28878 : Forces 14 118 11 [1,3,0,0,0,0,5,7,9,0,10,6,2] [] Required := by
  refine collision 7 9 10 12 16 ?_
  decide +kernel

theorem step15383 : Forces 14 118 10 [1,3,0,0,0,0,5,7,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step28872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28873⟩, step28874⟩, step28875⟩, step28876⟩, True.intro⟩, True.intro⟩, True.intro⟩, step28877⟩, step28878⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28879 : Forces 14 118 11 [1,3,0,0,0,0,5,7,0,9,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xd9ab51b2d2814939344f34518828c2),(2,p 0xd9ab51529281293913cd24418820c2),(2,p 0xd5ac992940f3491c318818c2)] ?_
  decide +kernel

theorem step28880 : Forces 14 118 11 [1,3,10,0,0,0,5,7,0,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x16b5894a46962108)] ?_
  decide +kernel

theorem step53301 : Forces 14 118 12 [1,3,0,10,0,0,5,7,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step53302 : Forces 14 118 12 [1,3,11,10,0,0,5,7,0,9,0,6,2] [] Required := by
  refine priced 10001 [(108,p 0x366ad45ca4a0524e4d11ca40a51852882942),(215,p 0x366ad45ca4a0524e44f18a40a51852882942),(107,p 0x366ad454a4a0524e44f18a40a51852882942),(430,p 0xd9ab51529281293913c62902946),(215,p 0xd9ab51529281293913c52902946),(108,p 0x6cd5a8a94940949c89e2948),(322,p 0x6cb5a8a94940949c89e2948),(323,p 0x6cb5a8a94940949c89a2948)] ?_
  decide +kernel

theorem step135995 : Forces 14 118 14 [1,3,0,10,11,0,5,7,0,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step135996 : Forces 14 118 14 [1,3,13,10,11,0,5,7,0,9,0,6,2] [] Required := by
  refine priced 10001 [(526,p 0x366ad45ca4a0524e4483143188),(527,p 0x366ad454a4a0524e4483143188),(526,p 0x1b356a2a5250292722398a)] ?_
  decide +kernel

theorem step162502 : Forces 14 118 15 [1,3,0,10,11,13,5,7,0,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step162503 : Forces 14 118 15 [1,3,14,10,11,13,5,7,0,9,0,6,2] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step162504 : Forces 14 118 15 [1,3,0,10,11,13,5,7,14,9,0,6,2] [] Required := by
  refine collision 3 5 7 9 21 ?_
  decide +kernel

theorem step162505 : Forces 14 118 15 [1,3,0,10,11,13,5,7,0,9,14,6,2] [] Required := by
  refine collision 4 7 9 12 29 ?_
  decide +kernel

theorem step135997 : Forces 14 118 14 [1,3,0,10,11,13,5,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step162502 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162503⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162504⟩, True.intro⟩, step162505⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step135998 : Forces 14 118 14 [1,3,0,10,11,0,5,7,13,9,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a45ad04c831439882c518828c2),(278,p 0x366ad44c831439882c518828c2)] ?_
  decide +kernel

theorem step135999 : Forces 14 118 14 [1,3,0,10,11,0,5,7,0,9,13,6,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step92706 : Forces 14 118 13 [1,3,0,10,11,0,5,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step135995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step135996⟩, True.intro⟩, True.intro⟩, step135997⟩, True.intro⟩, True.intro⟩, step135998⟩, True.intro⟩, step135999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53303 : Forces 14 118 12 [1,3,0,10,11,0,5,7,0,9,0,6,2] [] Required := by
  refine advance 6 8 ?_ step92706
  decide +kernel

theorem step53304 : Forces 14 118 12 [1,3,0,10,0,11,5,7,0,9,0,6,2] [] Required := by
  refine priced 13 [(1,p 0x366ad45ca4a0524e25262239482c418820c2),(1,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step53305 : Forces 14 118 12 [1,3,0,10,0,0,5,7,11,9,0,6,2] [] Required := by
  refine priced 10001 [(684,p 0x1b356a1ab48b5a09a239482c518828c2),(85,p 0xd9ab50b5a49a239482c518828c2),(257,p 0x6cd5a899e314824418820c2),(256,p 0x6cb5a889e294824418820c2)] ?_
  decide +kernel

theorem step53306 : Forces 14 118 12 [1,3,0,10,0,0,5,7,0,9,11,6,2] [] Required := by
  refine priced 10002 [(833,p 0xb94940a49c8a2314824418820c2),(834,p 0xa94940949c89e294824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step28881 : Forces 14 118 11 [1,3,0,10,0,0,5,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step53301 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53302⟩, True.intro⟩, step53303⟩, step53304⟩, True.intro⟩, True.intro⟩, step53305⟩, True.intro⟩, step53306⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53307 : Forces 14 118 12 [1,3,0,0,10,0,5,7,0,9,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step53308 : Forces 14 118 12 [1,3,11,0,10,0,5,7,0,9,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2d6b1294863182108)] ?_
  decide +kernel

theorem step136000 : Forces 14 118 14 [1,3,0,11,10,0,5,7,0,9,0,6,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step136001 : Forces 14 118 14 [1,3,13,11,10,0,5,7,0,9,0,6,2] [] Required := by
  refine priced 10001 [(526,p 0x366ad45ca4a0524e4483143188),(527,p 0x366ad454a4a0524e4483143188),(526,p 0x1b356a2a5250292722398a)] ?_
  decide +kernel

theorem step162506 : Forces 14 118 15 [1,3,0,11,10,13,5,7,0,9,0,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c4a4c34518828c2),(2,p 0x366ad454a4a04a4e24418820c2),(2,p 0x356b264a501c318818c2)] ?_
  decide +kernel

theorem step162507 : Forces 14 118 15 [1,3,14,11,10,13,5,7,0,9,0,6,2] [] Required := by
  refine collision 2 4 5 8 25 ?_
  decide +kernel

theorem step162508 : Forces 14 118 15 [1,3,0,11,10,13,5,7,14,9,0,6,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step162509 : Forces 14 118 15 [1,3,0,11,10,13,5,7,0,9,14,6,2] [] Required := by
  refine collision 4 6 9 11 23 ?_
  decide +kernel

theorem step136002 : Forces 14 118 14 [1,3,0,11,10,13,5,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step162506 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162507⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step162508⟩, True.intro⟩, step162509⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136003 : Forces 14 118 14 [1,3,0,11,10,0,5,7,13,9,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xd9ab50d5a45ad04c831439882c518828c2),(278,p 0x366ad44c831439882c518828c2)] ?_
  decide +kernel

theorem step136004 : Forces 14 118 14 [1,3,0,11,10,0,5,7,0,9,13,6,2] [] Required := by
  refine collision 3 5 10 13 21 ?_
  decide +kernel

theorem step92707 : Forces 14 118 13 [1,3,0,11,10,0,5,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step136000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136001⟩, True.intro⟩, True.intro⟩, step136002⟩, True.intro⟩, True.intro⟩, step136003⟩, True.intro⟩, step136004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53309 : Forces 14 118 12 [1,3,0,11,10,0,5,7,0,9,0,6,2] [] Required := by
  refine advance 6 8 ?_ step92707
  decide +kernel

theorem step53310 : Forces 14 118 12 [1,3,0,0,10,11,5,7,0,9,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x1b356a2a5250292712930d24418820c2),(834,p 0xd9ab515292812938d24418820c2)] ?_
  decide +kernel

theorem step53311 : Forces 14 118 12 [1,3,0,0,10,0,5,7,11,9,0,6,2] [] Required := by
  refine priced 10000 [(385,p 0x1b356a1ab48b5a0a92628f2c518828c2),(128,p 0x1b356a1ab48b5a0990628f2c518828c2),(256,p 0xd9ab50b5a4990628d2c518828c2),(513,p 0x6cd5a888e628b24418820c2)] ?_
  decide +kernel

theorem step136005 : Forces 14 118 14 [1,3,0,0,10,0,5,7,0,9,11,6,2] [13] Required := by
  refine priced 58 [(4,p 0xd96940a49c990628f34518828c2),(2,p 0xa94940949c88e628d24418820c2),(2,p 0x4c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step136006 : Forces 14 118 14 [1,3,13,0,10,0,5,7,0,9,11,6,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step162510 : Forces 14 118 15 [1,3,0,13,10,0,5,7,0,9,11,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step162511 : Forces 14 118 15 [1,3,14,13,10,0,5,7,0,9,11,6,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step162512 : Forces 14 118 15 [1,3,0,13,10,14,5,7,0,9,11,6,2] [] Required := by
  refine collision 5 7 10 13 19 ?_
  decide +kernel

theorem step162513 : Forces 14 118 15 [1,3,0,13,10,0,5,7,14,9,11,6,2] [] Required := by
  refine collision 6 9 9 12 26 ?_
  decide +kernel

theorem step136007 : Forces 14 118 14 [1,3,0,13,10,0,5,7,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step162510 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step162511⟩, True.intro⟩, True.intro⟩, step162512⟩, True.intro⟩, True.intro⟩, step162513⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step136008 : Forces 14 118 14 [1,3,0,0,10,13,5,7,0,9,11,6,2] [] Required := by
  refine collision 4 7 9 13 28 ?_
  decide +kernel

theorem step136009 : Forces 14 118 14 [1,3,0,0,10,0,5,7,13,9,11,6,2] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step92708 : Forces 14 118 13 [1,3,0,0,10,0,5,7,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step136005 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step136006⟩, step136007⟩, True.intro⟩, step136008⟩, True.intro⟩, True.intro⟩, step136009⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53312 : Forces 14 118 12 [1,3,0,0,10,0,5,7,0,9,11,6,2] [] Required := by
  refine advance 6 8 ?_ step92708
  decide +kernel

theorem step28882 : Forces 14 118 11 [1,3,0,0,10,0,5,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step53307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53308⟩, step53309⟩, True.intro⟩, step53310⟩, True.intro⟩, True.intro⟩, step53311⟩, True.intro⟩, step53312⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28883 : Forces 14 118 11 [1,3,0,0,0,10,5,7,0,9,0,6,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a8a94940a49c4a4c44d24418820c2),(834,p 0x366ad454a4a04a4e44d24418820c2)] ?_
  decide +kernel

theorem step28884 : Forces 14 118 11 [1,3,0,0,0,0,5,7,10,9,0,6,2] [] Required := by
  refine priced 10000 [(417,p 0x366ad4356916b4154cf2c518828c2),(416,p 0x366ad4356916b41344d2c518828c2),(417,p 0xd96b5113cb24418820c2)] ?_
  decide +kernel

theorem step28885 : Forces 14 118 11 [1,3,0,0,0,0,5,7,0,9,10,6,2] [] Required := by
  refine priced 10 [(1,p 0x1729281293913cb24418820c2),(1,p 0x1525281293913cb24318818c2),(2,p 0x162108)] ?_
  decide +kernel

theorem step15384 : Forces 14 118 10 [1,3,0,0,0,0,5,7,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step28879 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28880⟩, step28881⟩, step28882⟩, step28883⟩, True.intro⟩, True.intro⟩, step28884⟩, True.intro⟩, step28885⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
