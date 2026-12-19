import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21052 : Forces 14 118 10 [1,6,0,0,0,0,4,8,0,0,0,3,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6db2d2814939344f34518828c2),(2,p 0x1b6d529281293913cd24418820c2),(2,p 0xdaa992940f3491c318818c2)] ?_
  decide +kernel

theorem step39184 : Forces 14 118 11 [1,6,9,0,0,0,4,8,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a278c41852082902),(2,p 0xdb6a94940949c89e68841842082102),(2,p 0x6d54c94a079a2108)] ?_
  decide +kernel

theorem step39185 : Forces 14 118 11 [1,6,9,10,0,0,4,8,0,0,0,3,2] [] Required := by
  refine priced 10002 [(222,p 0x6db54a4a0524e4d11ca40c51852882942),(45,p 0x6db54a4a04a4e44f18a40a51852882942),(266,p 0x1b6d529281293913c62902946),(45,p 0x1b6d529281293913c52902946),(178,p 0x1b65529281293913c52902946),(888,p 0x1b65529281293913452902946),(89,p 0xdb2a94940949c89a2948),(45,p 0xdb2a92940949c89a2948),(178,p 0xdaaa92940949c89a2948)] ?_
  decide +kernel

theorem step74730 : Forces 14 118 12 [1,6,9,0,10,0,4,8,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step74731 : Forces 14 118 12 [1,6,9,11,10,0,4,8,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e4473143188)] ?_
  decide +kernel

theorem step74732 : Forces 14 118 12 [1,6,9,0,10,11,4,8,0,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step155275 : Forces 14 118 14 [1,6,9,0,10,0,4,8,11,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step155276 : Forces 14 118 14 [1,6,9,13,10,0,4,8,11,0,0,3,2] [] Required := by
  refine collision 3 5 6 9 23 ?_
  decide +kernel

theorem step155277 : Forces 14 118 14 [1,6,9,0,10,13,4,8,11,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step171006 : Forces 14 118 15 [1,6,9,0,10,0,4,8,11,13,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step171007 : Forces 14 118 15 [1,6,9,14,10,0,4,8,11,13,0,3,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step171008 : Forces 14 118 15 [1,6,9,0,10,14,4,8,11,13,0,3,2] [] Required := by
  refine collision 4 6 8 10 24 ?_
  decide +kernel

theorem step171009 : Forces 14 118 15 [1,6,9,0,10,0,4,8,11,13,14,3,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step155278 : Forces 14 118 14 [1,6,9,0,10,0,4,8,11,13,0,3,2] [] Required := by
  refine splitGap ?_ step171006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171007⟩, True.intro⟩, step171008⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171009⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155279 : Forces 14 118 14 [1,6,9,0,10,0,4,8,11,0,13,3,2] [] Required := by
  refine collision 0 3 10 12 16 ?_
  decide +kernel

theorem step122226 : Forces 14 118 13 [1,6,9,0,10,0,4,8,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step155275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155276⟩, True.intro⟩, step155277⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155278⟩, step155279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74733 : Forces 14 118 12 [1,6,9,0,10,0,4,8,11,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step122226
  decide +kernel

theorem step74734 : Forces 14 118 12 [1,6,9,0,10,0,4,8,0,11,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x366ad454a4a0524e44831458a41842082102)] ?_
  decide +kernel

theorem step74735 : Forces 14 118 12 [1,6,9,0,10,0,4,8,0,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39186 : Forces 14 118 11 [1,6,9,0,10,0,4,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step74730 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74731⟩, True.intro⟩, step74732⟩, True.intro⟩, True.intro⟩, step74733⟩, step74734⟩, step74735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39187 : Forces 14 118 11 [1,6,9,0,0,10,4,8,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e25262268841842082102)] ?_
  decide +kernel

theorem step74736 : Forces 14 118 12 [1,6,9,0,0,0,4,8,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a278c41852082902),(2,p 0x36d94a48a52089e68841842082102),(2,p 0x6ca52879a2108)] ?_
  decide +kernel

theorem step74737 : Forces 14 118 12 [1,6,9,11,0,0,4,8,10,0,0,3,2] [] Required := by
  refine priced 10000 [(1250,p 0xdb25292294814a3913c52902946),(833,p 0x1b54a52489a2948),(417,p 0x6d529491a294a)] ?_
  decide +kernel

theorem step155280 : Forces 14 118 14 [1,6,9,0,11,0,4,8,10,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step155281 : Forces 14 118 14 [1,6,9,13,11,0,4,8,10,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step155282 : Forces 14 118 14 [1,6,9,0,11,13,4,8,10,0,0,3,2] [] Required := by
  refine priced 10 [(1,p 0x1b5ca52458a41842082102),(2,p 0x6d52949122106)] ?_
  decide +kernel

theorem step171010 : Forces 14 118 15 [1,6,9,0,11,0,4,8,10,13,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step171011 : Forces 14 118 15 [1,6,9,14,11,0,4,8,10,13,0,3,2] [] Required := by
  refine collision 2 4 8 10 23 ?_
  decide +kernel

theorem step171012 : Forces 14 118 15 [1,6,9,0,11,14,4,8,10,13,0,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step171013 : Forces 14 118 15 [1,6,9,0,11,0,4,8,10,13,14,3,2] [] Required := by
  refine priced 5 [(1,p 0xf18c5122106),(1,p 0x18c6122106),(1,p 0x63182108)] ?_
  decide +kernel

theorem step155283 : Forces 14 118 14 [1,6,9,0,11,0,4,8,10,13,0,3,2] [] Required := by
  refine splitGap ?_ step171010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171011⟩, True.intro⟩, step171012⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155284 : Forces 14 118 14 [1,6,9,0,11,0,4,8,10,0,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step122227 : Forces 14 118 13 [1,6,9,0,11,0,4,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step155280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155281⟩, True.intro⟩, step155282⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155283⟩, step155284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74738 : Forces 14 118 12 [1,6,9,0,11,0,4,8,10,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step122227
  decide +kernel

theorem step74739 : Forces 14 118 12 [1,6,9,0,0,11,4,8,10,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 15 ?_
  decide +kernel

theorem step74740 : Forces 14 118 12 [1,6,9,0,0,0,4,8,10,11,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x6cd5a89a258a41842082102),(834,p 0x6cd5a889e58a41842082102)] ?_
  decide +kernel

theorem step74741 : Forces 14 118 12 [1,6,9,0,0,0,4,8,10,0,11,3,2] [] Required := by
  refine collision 0 3 10 13 16 ?_
  decide +kernel

theorem step39188 : Forces 14 118 11 [1,6,9,0,0,0,4,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step74736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74737⟩, step74738⟩, step74739⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74740⟩, step74741⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39189 : Forces 14 118 11 [1,6,9,0,0,0,4,8,0,10,0,3,2] [] Required := by
  refine priced 10002 [(556,p 0x6cd5a8a94940a49c8a258a41842082102),(555,p 0x6cd5a8a94940a49c89e58a41842082102),(556,p 0x6cd5a8a94940949c89e58a41842082102),(555,p 0x25291e294a)] ?_
  decide +kernel

theorem step39190 : Forces 14 118 11 [1,6,9,0,0,0,4,8,0,0,10,3,2] [] Required := by
  refine collision 1 3 10 13 15 ?_
  decide +kernel

theorem step21053 : Forces 14 118 10 [1,6,9,0,0,0,4,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39184 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39185⟩, step39186⟩, step39187⟩, True.intro⟩, True.intro⟩, step39188⟩, step39189⟩, step39190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39191 : Forces 14 118 11 [1,6,0,9,0,0,4,8,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c9a2394834518828c2),(2,p 0xdb6a94940949c89e314824418820c2),(2,p 0x1b55325281e314a1c318818c2)] ?_
  decide +kernel

theorem step39192 : Forces 14 118 11 [1,6,10,9,0,0,4,8,0,0,0,3,2] [] Required := by
  refine priced 10002 [(222,p 0x6db54a4a0524e4d11ca40c51852882942),(45,p 0x6db54a4a04a4e44f18a40a51852882942),(266,p 0x1b6d529281293913c62902946),(45,p 0x1b6d529281293913c52902946),(178,p 0x1b65529281293913c52902946),(888,p 0x1b65529281293913452902946),(89,p 0xdb2a94940949c89a2948),(45,p 0xdb2a92940949c89a2948),(178,p 0xdaaa92940949c89a2948)] ?_
  decide +kernel

theorem step74742 : Forces 14 118 12 [1,6,0,9,10,0,4,8,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step74743 : Forces 14 118 12 [1,6,11,9,10,0,4,8,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e4473143188)] ?_
  decide +kernel

theorem step74744 : Forces 14 118 12 [1,6,0,9,10,11,4,8,0,0,0,3,2] [] Required := by
  refine priced 10000 [(189,p 0xdb6d94940a49c4a4c2c518828c2),(377,p 0xdb6c94940a49c4a4c2c518828c2),(189,p 0xdb6c94940a49c4a4c2c418820c2),(94,p 0x6db5494a04a4e24418820c2),(189,p 0x6d95494a04a4e24418820c2),(377,p 0x6d95494a04a4e24318818c2),(94,p 0x6d75494a04a4e24318818c2)] ?_
  decide +kernel

theorem step74745 : Forces 14 118 12 [1,6,0,9,10,0,4,8,11,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step155285 : Forces 14 118 14 [1,6,0,9,10,0,4,8,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step155286 : Forces 14 118 14 [1,6,13,9,10,0,4,8,0,11,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step155287 : Forces 14 118 14 [1,6,0,9,10,13,4,8,0,11,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a8a94940a49c4a4c2c418820c2)] ?_
  decide +kernel

theorem step155288 : Forces 14 118 14 [1,6,0,9,10,0,4,8,13,11,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step171014 : Forces 14 118 15 [1,6,0,9,10,0,4,8,0,11,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171015 : Forces 14 118 15 [1,6,14,9,10,0,4,8,0,11,13,3,2] [] Required := by
  refine collision 1 4 9 13 29 ?_
  decide +kernel

theorem step171016 : Forces 14 118 15 [1,6,0,9,10,14,4,8,0,11,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step171017 : Forces 14 118 15 [1,6,0,9,10,0,4,8,14,11,13,3,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step155289 : Forces 14 118 14 [1,6,0,9,10,0,4,8,0,11,13,3,2] [] Required := by
  refine splitGap ?_ step171014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171015⟩, True.intro⟩, True.intro⟩, step171016⟩, True.intro⟩, True.intro⟩, step171017⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122228 : Forces 14 118 13 [1,6,0,9,10,0,4,8,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step155285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155286⟩, True.intro⟩, True.intro⟩, step155287⟩, True.intro⟩, True.intro⟩, step155288⟩, True.intro⟩, step155289⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74746 : Forces 14 118 12 [1,6,0,9,10,0,4,8,0,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step122228
  decide +kernel

theorem step155290 : Forces 14 118 14 [1,6,0,9,10,0,4,8,0,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step155291 : Forces 14 118 14 [1,6,13,9,10,0,4,8,0,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step155292 : Forces 14 118 14 [1,6,0,9,10,13,4,8,0,0,11,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b5494a04a4e24418820c2),(1666,p 0x2a4a52),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step179436 : Forces 14 118 16 [1,6,0,9,10,0,4,8,13,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step179437 : Forces 14 118 16 [1,6,15,9,10,0,4,8,13,0,11,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step179438 : Forces 14 118 16 [1,6,0,9,10,15,4,8,13,0,11,3,2] [] Required := by
  refine collision 4 6 6 9 25 ?_
  decide +kernel

theorem step186096 : Forces 14 118 18 [1,6,0,9,10,0,4,8,13,15,11,3,2] [17] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step186097 : Forces 14 118 18 [1,6,17,9,10,0,4,8,13,15,11,3,2] [] Required := by
  refine collision 2 4 9 11 26 ?_
  decide +kernel

theorem step186098 : Forces 14 118 18 [1,6,0,9,10,17,4,8,13,15,11,3,2] [] Required := by
  refine collision 4 7 9 13 31 ?_
  decide +kernel

theorem step184193 : Forces 14 118 17 [1,6,0,9,10,0,4,8,13,15,11,3,2] [] Required := by
  refine splitGap ?_ step186096 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186097⟩, True.intro⟩, True.intro⟩, step186098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179439 : Forces 14 118 16 [1,6,0,9,10,0,4,8,13,15,11,3,2] [] Required := by
  refine advance 10 13 ?_ step184193
  decide +kernel

theorem step171018 : Forces 14 118 15 [1,6,0,9,10,0,4,8,13,0,11,3,2] [] Required := by
  refine splitGap ?_ step179436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179437⟩, True.intro⟩, True.intro⟩, step179438⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179439⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155293 : Forces 14 118 14 [1,6,0,9,10,0,4,8,13,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171018
  decide +kernel

theorem step179440 : Forces 14 118 16 [1,6,0,9,10,0,4,8,0,13,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step179441 : Forces 14 118 16 [1,6,15,9,10,0,4,8,0,13,11,3,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step179442 : Forces 14 118 16 [1,6,0,9,10,15,4,8,0,13,11,3,2] [] Required := by
  refine collision 4 7 9 13 29 ?_
  decide +kernel

theorem step179443 : Forces 14 118 16 [1,6,0,9,10,0,4,8,15,13,11,3,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step171019 : Forces 14 118 15 [1,6,0,9,10,0,4,8,0,13,11,3,2] [] Required := by
  refine splitGap ?_ step179440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179441⟩, True.intro⟩, True.intro⟩, step179442⟩, True.intro⟩, True.intro⟩, step179443⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155294 : Forces 14 118 14 [1,6,0,9,10,0,4,8,0,13,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171019
  decide +kernel

theorem step122229 : Forces 14 118 13 [1,6,0,9,10,0,4,8,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step155290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155291⟩, True.intro⟩, True.intro⟩, step155292⟩, True.intro⟩, True.intro⟩, step155293⟩, step155294⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74747 : Forces 14 118 12 [1,6,0,9,10,0,4,8,0,0,11,3,2] [] Required := by
  refine advance 6 8 ?_ step122229
  decide +kernel

theorem step39193 : Forces 14 118 11 [1,6,0,9,10,0,4,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step74742 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74743⟩, True.intro⟩, True.intro⟩, step74744⟩, True.intro⟩, True.intro⟩, step74745⟩, step74746⟩, step74747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39194 : Forces 14 118 11 [1,6,0,9,0,10,4,8,0,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x6db5ca4a04a4e25262239482c418820c2),(1,p 0x6db54a4a04a4e252622394824418820c2),(2,p 0x6db54a4a04a4e25261e314824418820c2)] ?_
  decide +kernel

theorem step74748 : Forces 14 118 12 [1,6,0,9,0,0,4,8,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c9a2394834518828c2),(2,p 0x36d94a48a52089e314824418820c2),(2,p 0x1b294a1e314a1c318818c2)] ?_
  decide +kernel

theorem step74749 : Forces 14 118 12 [1,6,11,9,0,0,4,8,10,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step155295 : Forces 14 118 14 [1,6,0,9,11,0,4,8,10,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step155296 : Forces 14 118 14 [1,6,13,9,11,0,4,8,10,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 22 ?_
  decide +kernel

theorem step155297 : Forces 14 118 14 [1,6,0,9,11,13,4,8,10,0,0,3,2] [] Required := by
  refine priced 10001 [(909,p 0x36d9aa48a520528e2c518828c2),(455,p 0xdaa529224318818c2)] ?_
  decide +kernel

theorem step155298 : Forces 14 118 14 [1,6,0,9,11,0,4,8,10,13,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step155299 : Forces 14 118 14 [1,6,0,9,11,0,4,8,10,0,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step122230 : Forces 14 118 13 [1,6,0,9,11,0,4,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step155295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155296⟩, True.intro⟩, True.intro⟩, step155297⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155298⟩, step155299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74750 : Forces 14 118 12 [1,6,0,9,11,0,4,8,10,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step122230
  decide +kernel

theorem step74751 : Forces 14 118 12 [1,6,0,9,0,11,4,8,10,0,0,3,2] [] Required := by
  refine priced 10000 [(816,p 0x1b6cb524529029472239482c418820c2),(408,p 0xdb6529229481e314824418820c2),(409,p 0x6d529491a294824318818c2),(204,p 0xd94a50529418c6)] ?_
  decide +kernel

theorem step74752 : Forces 14 118 12 [1,6,0,9,0,0,4,8,10,11,0,3,2] [] Required := by
  refine priced 5000 [(326,p 0xd9ab50d5a49a239482c518828c2),(109,p 0xd9ab50b5a49a239482c418820c2),(217,p 0x6cd5a889e294824418820c2)] ?_
  decide +kernel

theorem step74753 : Forces 14 118 12 [1,6,0,9,0,0,4,8,10,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x529434529418c6)] ?_
  decide +kernel

theorem step39195 : Forces 14 118 11 [1,6,0,9,0,0,4,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step74748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74749⟩, True.intro⟩, step74750⟩, step74751⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74752⟩, step74753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74754 : Forces 14 118 12 [1,6,0,9,0,0,4,8,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c9a2394834518828c2),(2,p 0x6cd5a8a94940949c89e314824418820c2),(2,p 0x1ab59325281e314a1c318818c2)] ?_
  decide +kernel

theorem step74755 : Forces 14 118 12 [1,6,11,9,0,0,4,8,0,10,0,3,2] [] Required := by
  refine priced 10002 [(333,p 0x366ad454a4a0524e4cf18a40a51852882942),(334,p 0xd9ab51529281493933c62902946),(333,p 0xd9ab51529281493913c62902946),(667,p 0xd9ab51529281293913c52902946)] ?_
  decide +kernel

theorem step155300 : Forces 14 118 14 [1,6,0,9,11,0,4,8,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step155301 : Forces 14 118 14 [1,6,13,9,11,0,4,8,0,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step155302 : Forces 14 118 14 [1,6,0,9,11,13,4,8,0,10,0,3,2] [] Required := by
  refine priced 13 [(1,p 0x6cd5a8b94940a49c4a4c2c418820c2),(1,p 0x366ad454a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step155303 : Forces 14 118 14 [1,6,0,9,11,0,4,8,13,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step171020 : Forces 14 118 15 [1,6,0,9,11,0,4,8,0,10,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171021 : Forces 14 118 15 [1,6,14,9,11,0,4,8,0,10,13,3,2] [] Required := by
  refine collision 2 4 9 11 23 ?_
  decide +kernel

theorem step171022 : Forces 14 118 15 [1,6,0,9,11,14,4,8,0,10,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step171023 : Forces 14 118 15 [1,6,0,9,11,0,4,8,14,10,13,3,2] [] Required := by
  refine collision 6 9 9 12 26 ?_
  decide +kernel

theorem step155304 : Forces 14 118 14 [1,6,0,9,11,0,4,8,0,10,13,3,2] [] Required := by
  refine splitGap ?_ step171020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171021⟩, True.intro⟩, True.intro⟩, step171022⟩, True.intro⟩, True.intro⟩, step171023⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122231 : Forces 14 118 13 [1,6,0,9,11,0,4,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step155300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155301⟩, True.intro⟩, True.intro⟩, step155302⟩, True.intro⟩, True.intro⟩, step155303⟩, True.intro⟩, step155304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74756 : Forces 14 118 12 [1,6,0,9,11,0,4,8,0,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step122231
  decide +kernel

theorem step74757 : Forces 14 118 12 [1,6,0,9,0,11,4,8,0,10,0,3,2] [] Required := by
  refine priced 9998 [(385,p 0x366ad464a4a0524e25262239482c418820c2),(384,p 0x366ad454a4a0524e25262239482c418820c2),(769,p 0x1b356a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step74758 : Forces 14 118 12 [1,6,0,9,0,0,4,8,11,10,0,3,2] [] Required := by
  refine priced 5000 [(326,p 0xd9ab50d5a49a239482c518828c2),(109,p 0xd9ab50b5a49a239482c418820c2),(217,p 0x6cd5a889e294824418820c2)] ?_
  decide +kernel

theorem step74759 : Forces 14 118 12 [1,6,0,9,0,0,4,8,0,10,11,3,2] [] Required := by
  refine priced 10002 [(1667,p 0xa94940949c89e294824418820c2),(1666,p 0x25291a294a),(1667,p 0x294a)] ?_
  decide +kernel

theorem step39196 : Forces 14 118 11 [1,6,0,9,0,0,4,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step74754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74755⟩, True.intro⟩, step74756⟩, step74757⟩, True.intro⟩, True.intro⟩, step74758⟩, True.intro⟩, step74759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39197 : Forces 14 118 11 [1,6,0,9,0,0,4,8,0,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x2a4a5234529418c6)] ?_
  decide +kernel

theorem step21054 : Forces 14 118 10 [1,6,0,9,0,0,4,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39192⟩, True.intro⟩, step39193⟩, step39194⟩, True.intro⟩, True.intro⟩, step39195⟩, step39196⟩, step39197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39198 : Forces 14 118 11 [1,6,0,0,9,0,4,8,0,0,0,3,2] [10] Required := by
  refine priced 58 [(4,p 0xdb6d96940a49c990628f34518828c2),(2,p 0xdb6a94940949c88e628d24418820c2),(2,p 0x6d54c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step74760 : Forces 14 118 12 [1,6,10,0,9,0,4,8,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c831478c41852082902),(2,p 0x6db54a4a04a4e44731468841842082102),(2,p 0x36aa64a503c63142108)] ?_
  decide +kernel

theorem step74761 : Forces 14 118 12 [1,6,10,11,9,0,4,8,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e4473143188)] ?_
  decide +kernel

theorem step74762 : Forces 14 118 12 [1,6,10,0,9,11,4,8,0,0,0,3,2] [] Required := by
  refine priced 1 [(1,p 0x175494a42108)] ?_
  decide +kernel

theorem step155305 : Forces 14 118 14 [1,6,10,0,9,0,4,8,11,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c831478c41852082902),(2,p 0x1b6ca524529044731468841842082102),(2,p 0x3652943c63142108)] ?_
  decide +kernel

theorem step155306 : Forces 14 118 14 [1,6,10,13,9,0,4,8,11,0,0,3,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step155307 : Forces 14 118 14 [1,6,10,0,9,13,4,8,11,0,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step171024 : Forces 14 118 15 [1,6,10,0,9,0,4,8,11,13,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step171025 : Forces 14 118 15 [1,6,10,14,9,0,4,8,11,13,0,3,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step171026 : Forces 14 118 15 [1,6,10,0,9,14,4,8,11,13,0,3,2] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step171027 : Forces 14 118 15 [1,6,10,0,9,0,4,8,11,13,14,3,2] [] Required := by
  refine collision 7 9 10 13 19 ?_
  decide +kernel

theorem step155308 : Forces 14 118 14 [1,6,10,0,9,0,4,8,11,13,0,3,2] [] Required := by
  refine splitGap ?_ step171024 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171025⟩, True.intro⟩, step171026⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155309 : Forces 14 118 14 [1,6,10,0,9,0,4,8,11,0,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step122232 : Forces 14 118 13 [1,6,10,0,9,0,4,8,11,0,0,3,2] [] Required := by
  refine splitGap ?_ step155305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155306⟩, True.intro⟩, step155307⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155308⟩, step155309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74763 : Forces 14 118 12 [1,6,10,0,9,0,4,8,11,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step122232
  decide +kernel

theorem step155310 : Forces 14 118 14 [1,6,10,0,9,0,4,8,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step155311 : Forces 14 118 14 [1,6,10,13,9,0,4,8,0,11,0,3,2] [] Required := by
  refine priced 10003 [(417,p 0x366ad454a4a0524e4c83143988),(1250,p 0x1b356a2a5250252722398a)] ?_
  decide +kernel

theorem step155312 : Forces 14 118 14 [1,6,10,0,9,13,4,8,0,11,0,3,2] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step171028 : Forces 14 118 15 [1,6,10,0,9,0,4,8,13,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step171029 : Forces 14 118 15 [1,6,10,14,9,0,4,8,13,11,0,3,2] [] Required := by
  refine collision 2 4 8 10 24 ?_
  decide +kernel

theorem step179444 : Forces 14 118 16 [1,6,10,0,9,14,4,8,13,11,0,3,2] [15] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a078c41852082902),(2,p 0x6cd5a868841842082102),(2,p 0xd5ac2108)] ?_
  decide +kernel

theorem step179445 : Forces 14 118 16 [1,6,10,15,9,14,4,8,13,11,0,3,2] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step179446 : Forces 14 118 16 [1,6,10,0,9,14,4,8,13,11,15,3,2] [] Required := by
  refine collision 5 7 10 12 18 ?_
  decide +kernel

theorem step171030 : Forces 14 118 15 [1,6,10,0,9,14,4,8,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step179444 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step179445⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step171031 : Forces 14 118 15 [1,6,10,0,9,0,4,8,13,11,14,3,2] [] Required := by
  refine collision 0 3 10 12 17 ?_
  decide +kernel

theorem step155313 : Forces 14 118 14 [1,6,10,0,9,0,4,8,13,11,0,3,2] [] Required := by
  refine splitGap ?_ step171028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171029⟩, True.intro⟩, step171030⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171031⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155314 : Forces 14 118 14 [1,6,10,0,9,0,4,8,0,11,13,3,2] [] Required := by
  refine collision 1 3 10 12 16 ?_
  decide +kernel

theorem step122233 : Forces 14 118 13 [1,6,10,0,9,0,4,8,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step155310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155311⟩, True.intro⟩, step155312⟩, True.intro⟩, True.intro⟩, step155313⟩, True.intro⟩, step155314⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74764 : Forces 14 118 12 [1,6,10,0,9,0,4,8,0,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step122233
  decide +kernel

theorem step74765 : Forces 14 118 12 [1,6,10,0,9,0,4,8,0,0,11,3,2] [] Required := by
  refine collision 1 3 10 13 16 ?_
  decide +kernel

theorem step39199 : Forces 14 118 11 [1,6,10,0,9,0,4,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step74760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step74761⟩, True.intro⟩, step74762⟩, True.intro⟩, True.intro⟩, step74763⟩, step74764⟩, step74765⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74766 : Forces 14 118 12 [1,6,0,10,9,0,4,8,0,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db6cb4a0524e4c8314398834518828c2),(2,p 0x6db54a4a04a4e447314318824418820c2),(2,p 0x1b55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step74767 : Forces 14 118 12 [1,6,11,10,9,0,4,8,0,0,0,3,2] [] Required := by
  refine priced 6 [(1,p 0x6db54a4a04a4e4473143188)] ?_
  decide +kernel

theorem step74768 : Forces 14 118 12 [1,6,0,10,9,11,4,8,0,0,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0xdb6d94940a49c4a4c2c518828c2),(357,p 0x6d95494a04a4e24418820c2),(358,p 0x6d95494a04a4e24318818c2)] ?_
  decide +kernel

theorem step74769 : Forces 14 118 12 [1,6,0,10,9,0,4,8,11,0,0,3,2] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step155315 : Forces 14 118 14 [1,6,0,10,9,0,4,8,0,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step155316 : Forces 14 118 14 [1,6,13,10,9,0,4,8,0,11,0,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step155317 : Forces 14 118 14 [1,6,0,10,9,13,4,8,0,11,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x6cd5a8a94940a49c4a4c2c418820c2)] ?_
  decide +kernel

theorem step155318 : Forces 14 118 14 [1,6,0,10,9,0,4,8,13,11,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step171032 : Forces 14 118 15 [1,6,0,10,9,0,4,8,0,11,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171033 : Forces 14 118 15 [1,6,14,10,9,0,4,8,0,11,13,3,2] [] Required := by
  refine collision 2 4 9 11 24 ?_
  decide +kernel

theorem step171034 : Forces 14 118 15 [1,6,0,10,9,14,4,8,0,11,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step171035 : Forces 14 118 15 [1,6,0,10,9,0,4,8,14,11,13,3,2] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step155319 : Forces 14 118 14 [1,6,0,10,9,0,4,8,0,11,13,3,2] [] Required := by
  refine splitGap ?_ step171032 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171033⟩, True.intro⟩, True.intro⟩, step171034⟩, True.intro⟩, True.intro⟩, step171035⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122234 : Forces 14 118 13 [1,6,0,10,9,0,4,8,0,11,0,3,2] [] Required := by
  refine splitGap ?_ step155315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155316⟩, True.intro⟩, True.intro⟩, step155317⟩, True.intro⟩, True.intro⟩, step155318⟩, True.intro⟩, step155319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74770 : Forces 14 118 12 [1,6,0,10,9,0,4,8,0,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step122234
  decide +kernel

theorem step155320 : Forces 14 118 14 [1,6,0,10,9,0,4,8,0,0,11,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b6cb4a0524e4c8314398834518828c2),(2,p 0x1b54a4a04a4e447314318824418820c2),(2,p 0x55325281e318a1c318818c2)] ?_
  decide +kernel

theorem step155321 : Forces 14 118 14 [1,6,13,10,9,0,4,8,0,0,11,3,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step155322 : Forces 14 118 14 [1,6,0,10,9,13,4,8,0,0,11,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1b5494a04a4e24418820c2),(1666,p 0x2a4a52),(1667,p 0x4a52)] ?_
  decide +kernel

theorem step179447 : Forces 14 118 16 [1,6,0,10,9,0,4,8,13,0,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0xd9aa48b520528e4c8314398834518828c2),(2,p 0x6ca5245290447314318824418820c2),(2,p 0x294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step179448 : Forces 14 118 16 [1,6,15,10,9,0,4,8,13,0,11,3,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step179449 : Forces 14 118 16 [1,6,0,10,9,15,4,8,13,0,11,3,2] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step186099 : Forces 14 118 18 [1,6,0,10,9,0,4,8,13,15,11,3,2] [17] Required := by
  refine priced 58 [(4,p 0x4c8314398834518828c2),(2,p 0x447314318824418820c2),(2,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step186100 : Forces 14 118 18 [1,6,17,10,9,0,4,8,13,15,11,3,2] [] Required := by
  refine collision 1 5 8 12 42 ?_
  decide +kernel

theorem step186101 : Forces 14 118 18 [1,6,0,10,9,17,4,8,13,15,11,3,2] [] Required := by
  refine collision 5 8 9 12 29 ?_
  decide +kernel

theorem step184194 : Forces 14 118 17 [1,6,0,10,9,0,4,8,13,15,11,3,2] [] Required := by
  refine splitGap ?_ step186099 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step186100⟩, True.intro⟩, True.intro⟩, step186101⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179450 : Forces 14 118 16 [1,6,0,10,9,0,4,8,13,15,11,3,2] [] Required := by
  refine advance 10 13 ?_ step184194
  decide +kernel

theorem step171036 : Forces 14 118 15 [1,6,0,10,9,0,4,8,13,0,11,3,2] [] Required := by
  refine splitGap ?_ step179447 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179448⟩, True.intro⟩, True.intro⟩, step179449⟩, True.intro⟩, True.intro⟩, True.intro⟩, step179450⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155323 : Forces 14 118 14 [1,6,0,10,9,0,4,8,13,0,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171036
  decide +kernel

theorem step179451 : Forces 14 118 16 [1,6,0,10,9,0,4,8,0,13,11,3,2] [15] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step179452 : Forces 14 118 16 [1,6,15,10,9,0,4,8,0,13,11,3,2] [] Required := by
  refine priced 5 [(1,p 0x2a4a50252722398a),(1,p 0x4a52)] ?_
  decide +kernel

theorem step179453 : Forces 14 118 16 [1,6,0,10,9,15,4,8,0,13,11,3,2] [] Required := by
  refine collision 5 8 9 12 27 ?_
  decide +kernel

theorem step179454 : Forces 14 118 16 [1,6,0,10,9,0,4,8,15,13,11,3,2] [] Required := by
  refine collision 6 9 9 12 27 ?_
  decide +kernel

theorem step171037 : Forces 14 118 15 [1,6,0,10,9,0,4,8,0,13,11,3,2] [] Required := by
  refine splitGap ?_ step179451 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179452⟩, True.intro⟩, True.intro⟩, step179453⟩, True.intro⟩, True.intro⟩, step179454⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155324 : Forces 14 118 14 [1,6,0,10,9,0,4,8,0,13,11,3,2] [] Required := by
  refine advance 10 12 ?_ step171037
  decide +kernel

theorem step122235 : Forces 14 118 13 [1,6,0,10,9,0,4,8,0,0,11,3,2] [] Required := by
  refine splitGap ?_ step155320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155321⟩, True.intro⟩, True.intro⟩, step155322⟩, True.intro⟩, True.intro⟩, step155323⟩, step155324⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74771 : Forces 14 118 12 [1,6,0,10,9,0,4,8,0,0,11,3,2] [] Required := by
  refine advance 6 8 ?_ step122235
  decide +kernel

theorem step39200 : Forces 14 118 11 [1,6,0,10,9,0,4,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step74766 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74767⟩, True.intro⟩, True.intro⟩, step74768⟩, True.intro⟩, True.intro⟩, step74769⟩, step74770⟩, step74771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39201 : Forces 14 118 11 [1,6,0,0,9,10,4,8,0,0,0,3,2] [] Required := by
  refine priced 10002 [(1111,p 0x36daa5250252712930d2c418820c2),(556,p 0x36daa5250252712930d24318818c2)] ?_
  decide +kernel

theorem step74772 : Forces 14 118 12 [1,6,0,0,9,0,4,8,10,0,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6db354916a40a51c990628f34518828c2),(2,p 0x36d94a48a52088e628d24418820c2),(2,p 0x6ca52878c62891c318818c2)] ?_
  decide +kernel

theorem step74773 : Forces 14 118 12 [1,6,11,0,9,0,4,8,10,0,0,3,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step155325 : Forces 14 118 14 [1,6,0,11,9,0,4,8,10,0,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x36d9aa48b520528e4c8314398834518828c2),(2,p 0x1b6ca5245290447314318824418820c2),(2,p 0x1b294a1e318a1c318818c2)] ?_
  decide +kernel

theorem step155326 : Forces 14 118 14 [1,6,13,11,9,0,4,8,10,0,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step155327 : Forces 14 118 14 [1,6,0,11,9,13,4,8,10,0,0,3,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step155328 : Forces 14 118 14 [1,6,0,11,9,0,4,8,10,13,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step155329 : Forces 14 118 14 [1,6,0,11,9,0,4,8,10,0,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step122236 : Forces 14 118 13 [1,6,0,11,9,0,4,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step155325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155326⟩, True.intro⟩, True.intro⟩, step155327⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155328⟩, step155329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74774 : Forces 14 118 12 [1,6,0,11,9,0,4,8,10,0,0,3,2] [] Required := by
  refine advance 6 8 ?_ step122236
  decide +kernel

theorem step74775 : Forces 14 118 12 [1,6,0,0,9,11,4,8,10,0,0,3,2] [] Required := by
  refine priced 25 [(1,p 0x36d9aa48d5206a8e294614a29344718838c2),(3,p 0x36a94a48b1c318818c2)] ?_
  decide +kernel

theorem step155330 : Forces 14 118 14 [1,6,0,0,9,0,4,8,10,11,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step171038 : Forces 14 118 15 [1,6,13,0,9,0,4,8,10,11,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step171039 : Forces 14 118 15 [1,6,13,14,9,0,4,8,10,11,0,3,2] [] Required := by
  refine collision 1 4 6 10 33 ?_
  decide +kernel

theorem step171040 : Forces 14 118 15 [1,6,13,0,9,14,4,8,10,11,0,3,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step171041 : Forces 14 118 15 [1,6,13,0,9,0,4,8,10,11,14,3,2] [] Required := by
  refine collision 1 3 10 13 19 ?_
  decide +kernel

theorem step155331 : Forces 14 118 14 [1,6,13,0,9,0,4,8,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step171038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171039⟩, True.intro⟩, step171040⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171041⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155332 : Forces 14 118 14 [1,6,0,13,9,0,4,8,10,11,0,3,2] [] Required := by
  refine collision 3 5 6 9 22 ?_
  decide +kernel

theorem step155333 : Forces 14 118 14 [1,6,0,0,9,13,4,8,10,11,0,3,2] [] Required := by
  refine collision 4 6 6 9 22 ?_
  decide +kernel

theorem step155334 : Forces 14 118 14 [1,6,0,0,9,0,4,8,10,11,13,3,2] [] Required := by
  refine collision 7 9 10 13 18 ?_
  decide +kernel

theorem step122237 : Forces 14 118 13 [1,6,0,0,9,0,4,8,10,11,0,3,2] [] Required := by
  refine splitGap ?_ step155330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155331⟩, step155332⟩, True.intro⟩, step155333⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155334⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74776 : Forces 14 118 12 [1,6,0,0,9,0,4,8,10,11,0,3,2] [] Required := by
  refine advance 6 8 ?_ step122237
  decide +kernel

theorem step74777 : Forces 14 118 12 [1,6,0,0,9,0,4,8,10,0,11,3,2] [] Required := by
  refine priced 1 [(1,p 0x529418c61218c6)] ?_
  decide +kernel

theorem step39202 : Forces 14 118 11 [1,6,0,0,9,0,4,8,10,0,0,3,2] [] Required := by
  refine splitGap ?_ step74772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74773⟩, step74774⟩, True.intro⟩, step74775⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74776⟩, step74777⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74778 : Forces 14 118 12 [1,6,0,0,9,0,4,8,0,10,0,3,2] [11] Required := by
  refine priced 58 [(4,p 0x6cd5a8d96940a49c990628f34518828c2),(2,p 0x6cd5a8a94940949c88e628d24418820c2),(2,p 0x6ad64c94a078c62891c318818c2)] ?_
  decide +kernel

theorem step155335 : Forces 14 118 14 [1,6,11,0,9,0,4,8,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c831478c41852082902),(2,p 0x366ad454a4a04a4e44731468841842082102),(2,p 0x356b264a503c63142108)] ?_
  decide +kernel

theorem step155336 : Forces 14 118 14 [1,6,11,13,9,0,4,8,0,10,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x366ad454a4a0524e4483143188),(834,p 0x1b356a2a5250292722398a)] ?_
  decide +kernel

theorem step155337 : Forces 14 118 14 [1,6,11,0,9,13,4,8,0,10,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step171042 : Forces 14 118 15 [1,6,11,0,9,0,4,8,13,10,0,3,2] [14] Required := by
  refine priced 58 [(4,p 0xd9ab50d5a45ad04c831478c41852082902),(2,p 0x366ad444731468841842082102),(2,p 0x6ad63c63142108)] ?_
  decide +kernel

theorem step171043 : Forces 14 118 15 [1,6,11,14,9,0,4,8,13,10,0,3,2] [] Required := by
  refine collision 3 5 8 10 23 ?_
  decide +kernel

theorem step171044 : Forces 14 118 15 [1,6,11,0,9,14,4,8,13,10,0,3,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step171045 : Forces 14 118 15 [1,6,11,0,9,0,4,8,13,10,14,3,2] [] Required := by
  refine collision 1 3 10 12 17 ?_
  decide +kernel

theorem step155338 : Forces 14 118 14 [1,6,11,0,9,0,4,8,13,10,0,3,2] [] Required := by
  refine splitGap ?_ step171042 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step171043⟩, True.intro⟩, step171044⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step171045⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step155339 : Forces 14 118 14 [1,6,11,0,9,0,4,8,0,10,13,3,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step122238 : Forces 14 118 13 [1,6,11,0,9,0,4,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step155335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step155336⟩, True.intro⟩, step155337⟩, True.intro⟩, True.intro⟩, step155338⟩, True.intro⟩, step155339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74779 : Forces 14 118 12 [1,6,11,0,9,0,4,8,0,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step122238
  decide +kernel

theorem step155340 : Forces 14 118 14 [1,6,0,11,9,0,4,8,0,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x366ad46cb4a0524e4c8314398834518828c2),(2,p 0x366ad454a4a04a4e447314318824418820c2),(2,p 0x1ab59325281e318a1c318818c2)] ?_
  decide +kernel

theorem step155341 : Forces 14 118 14 [1,6,13,11,9,0,4,8,0,10,0,3,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step155342 : Forces 14 118 14 [1,6,0,11,9,13,4,8,0,10,0,3,2] [] Required := by
  refine priced 10003 [(476,p 0x6cd5a8c94940a49c4a4c2c418820c2),(953,p 0x366ad454a4a0524e2c418820c2)] ?_
  decide +kernel

theorem step155343 : Forces 14 118 14 [1,6,0,11,9,0,4,8,13,10,0,3,2] [] Required := by
  refine priced 9 [(1,p 0x6cd5a86ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step171046 : Forces 14 118 15 [1,6,0,11,9,0,4,8,0,10,13,3,2] [14] Required := by
  refine priced 58 [(4,p 0x6cb4a0524e4c8314398834518828c2),(2,p 0x54a4a04a4e447314318824418820c2),(2,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step171047 : Forces 14 118 15 [1,6,14,11,9,0,4,8,0,10,13,3,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step171048 : Forces 14 118 15 [1,6,0,11,9,14,4,8,0,10,13,3,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step171049 : Forces 14 118 15 [1,6,0,11,9,0,4,8,14,10,13,3,2] [] Required := by
  refine collision 6 9 9 12 26 ?_
  decide +kernel

theorem step155344 : Forces 14 118 14 [1,6,0,11,9,0,4,8,0,10,13,3,2] [] Required := by
  refine splitGap ?_ step171046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step171047⟩, True.intro⟩, True.intro⟩, step171048⟩, True.intro⟩, True.intro⟩, step171049⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step122239 : Forces 14 118 13 [1,6,0,11,9,0,4,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step155340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155341⟩, True.intro⟩, True.intro⟩, step155342⟩, True.intro⟩, True.intro⟩, step155343⟩, True.intro⟩, step155344⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74780 : Forces 14 118 12 [1,6,0,11,9,0,4,8,0,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step122239
  decide +kernel

theorem step74781 : Forces 14 118 12 [1,6,0,0,9,11,4,8,0,10,0,3,2] [] Required := by
  refine priced 10002 [(833,p 0x1b356a2a5250292712930f2c418820c2),(278,p 0xd9ab515292812938d24418820c2),(556,p 0xd9ab515292812938b24318818c2),(277,p 0x18c6)] ?_
  decide +kernel

theorem step155345 : Forces 14 118 14 [1,6,0,0,9,0,4,8,11,10,0,3,2] [13] Required := by
  refine priced 58 [(4,p 0x1b356a1ab48b5a0990628f34518828c2),(2,p 0x6cd5a888e628d24418820c2),(2,p 0xd5ac78c62891c318818c2)] ?_
  decide +kernel

theorem step155346 : Forces 14 118 14 [1,6,13,0,9,0,4,8,11,10,0,3,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step155347 : Forces 14 118 14 [1,6,0,13,9,0,4,8,11,10,0,3,2] [] Required := by
  refine priced 10000 [(741,p 0xd9ab50d5a45ad04c831439882c518828c2),(370,p 0x6cd5a85ad24c831439882c518828c2)] ?_
  decide +kernel

theorem step155348 : Forces 14 118 14 [1,6,0,0,9,13,4,8,11,10,0,3,2] [] Required := by
  refine priced 10001 [(714,p 0x1b356a1ab48f2c518828c2),(357,p 0xd98b50b24418820c2),(358,p 0xd98b50b24318818c2)] ?_
  decide +kernel

theorem step155349 : Forces 14 118 14 [1,6,0,0,9,0,4,8,11,10,13,3,2] [] Required := by
  refine collision 6 9 9 11 23 ?_
  decide +kernel

theorem step122240 : Forces 14 118 13 [1,6,0,0,9,0,4,8,11,10,0,3,2] [] Required := by
  refine splitGap ?_ step155345 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step155346⟩, step155347⟩, True.intro⟩, step155348⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step155349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74782 : Forces 14 118 12 [1,6,0,0,9,0,4,8,11,10,0,3,2] [] Required := by
  refine advance 6 8 ?_ step122240
  decide +kernel

theorem step74783 : Forces 14 118 12 [1,6,0,0,9,0,4,8,0,10,11,3,2] [] Required := by
  refine priced 5 [(1,p 0xa92940949c88e628b24318818c2),(1,p 0x25291218c6),(1,p 0x2108)] ?_
  decide +kernel

theorem step39203 : Forces 14 118 11 [1,6,0,0,9,0,4,8,0,10,0,3,2] [] Required := by
  refine splitGap ?_ step74778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74779⟩, step74780⟩, True.intro⟩, step74781⟩, True.intro⟩, True.intro⟩, step74782⟩, True.intro⟩, step74783⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step39204 : Forces 14 118 11 [1,6,0,0,9,0,4,8,0,0,10,3,2] [] Required := by
  refine priced 1 [(1,p 0x2a4a5218c61218c6)] ?_
  decide +kernel

theorem step21055 : Forces 14 118 10 [1,6,0,0,9,0,4,8,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step39198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step39199⟩, step39200⟩, True.intro⟩, step39201⟩, True.intro⟩, True.intro⟩, step39202⟩, step39203⟩, step39204⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure14L118
