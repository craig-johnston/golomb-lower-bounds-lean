import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step34795 : Forces 13 101 9 [1,4,0,3,0,0,0,6,0,0,7,2] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step34796 : Forces 13 101 9 [1,4,8,3,0,0,0,6,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step133996 : Forces 13 101 11 [1,4,0,3,8,0,0,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step133997 : Forces 13 101 11 [1,4,10,3,8,0,0,6,0,0,7,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step133998 : Forces 13 101 11 [1,4,0,3,8,10,0,6,0,0,7,2] [] Required := by
  refine priced 9997 [(833,p 0x1964c4a0992730839441c834618830c2),(1667,p 0x5494a439ce),(833,p 0x5294)] ?_
  decide +kernel

theorem step302266 : Forces 13 101 13 [1,4,0,3,8,0,10,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step302267 : Forces 13 101 13 [1,4,12,3,8,0,10,6,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step302268 : Forces 13 101 13 [1,4,0,3,8,12,10,6,0,0,7,2] [] Required := by
  refine priced 10000 [(455,p 0x32c98940a49c4a4c34618830c2),(454,p 0x32c98940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step376559 : Forces 13 101 14 [1,4,0,3,8,0,10,6,12,0,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step376560 : Forces 13 101 14 [1,4,13,3,8,0,10,6,12,0,7,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step376561 : Forces 13 101 14 [1,4,0,3,8,13,10,6,12,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step417960 : Forces 13 101 15 [1,4,0,3,8,0,10,6,12,13,7,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step417961 : Forces 13 101 15 [1,4,14,3,8,0,10,6,12,13,7,2] [] Required := by
  refine collision 0 4 9 12 22 ?_
  decide +kernel

theorem step417962 : Forces 13 101 15 [1,4,0,3,8,14,10,6,12,13,7,2] [] Required := by
  refine collision 4 6 9 12 22 ?_
  decide +kernel

theorem step376562 : Forces 13 101 14 [1,4,0,3,8,0,10,6,12,13,7,2] [] Required := by
  refine splitGap ?_ step417960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417961⟩, True.intro⟩, True.intro⟩, step417962⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302269 : Forces 13 101 13 [1,4,0,3,8,0,10,6,12,0,7,2] [] Required := by
  refine splitGap ?_ step376559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376560⟩, True.intro⟩, True.intro⟩, step376561⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376562⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376563 : Forces 13 101 14 [1,4,0,3,8,0,10,6,0,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step376564 : Forces 13 101 14 [1,4,13,3,8,0,10,6,0,12,7,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step376565 : Forces 13 101 14 [1,4,0,3,8,13,10,6,0,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step376566 : Forces 13 101 14 [1,4,0,3,8,0,10,6,13,12,7,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step302270 : Forces 13 101 13 [1,4,0,3,8,0,10,6,0,12,7,2] [] Required := by
  refine splitGap ?_ step376563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376564⟩, True.intro⟩, True.intro⟩, step376565⟩, True.intro⟩, True.intro⟩, step376566⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209976 : Forces 13 101 12 [1,4,0,3,8,0,10,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step302266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302267⟩, True.intro⟩, True.intro⟩, step302268⟩, True.intro⟩, True.intro⟩, step302269⟩, step302270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step133999 : Forces 13 101 11 [1,4,0,3,8,0,10,6,0,0,7,2] [] Required := by
  refine advance 3 5 ?_ step209976
  decide +kernel

theorem step134000 : Forces 13 101 11 [1,4,0,3,8,0,0,6,10,0,7,2] [] Required := by
  refine priced 4999 [(345,p 0x19314918a4154c8314418834518828c2),(172,p 0x19314918a41344731439882c518828c2)] ?_
  decide +kernel

theorem step302271 : Forces 13 101 13 [1,4,0,3,8,0,0,6,0,10,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step302272 : Forces 13 101 13 [1,4,12,3,8,0,0,6,0,10,7,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step376567 : Forces 13 101 14 [1,4,0,3,8,12,0,6,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step376568 : Forces 13 101 14 [1,4,13,3,8,12,0,6,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step376569 : Forces 13 101 14 [1,4,0,3,8,12,13,6,0,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step376570 : Forces 13 101 14 [1,4,0,3,8,12,0,6,13,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step302273 : Forces 13 101 13 [1,4,0,3,8,12,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step376567 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376568⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376569⟩, True.intro⟩, step376570⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376571 : Forces 13 101 14 [1,4,0,3,8,0,12,6,0,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step376572 : Forces 13 101 14 [1,4,13,3,8,0,12,6,0,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step417963 : Forces 13 101 15 [1,4,0,3,8,13,12,6,0,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417964 : Forces 13 101 15 [1,4,14,3,8,13,12,6,0,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step417965 : Forces 13 101 15 [1,4,0,3,8,13,12,6,14,10,7,2] [] Required := by
  refine collision 4 7 8 12 33 ?_
  decide +kernel

theorem step376573 : Forces 13 101 14 [1,4,0,3,8,13,12,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step417963 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417964⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417965⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376574 : Forces 13 101 14 [1,4,0,3,8,0,12,6,13,10,7,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step302274 : Forces 13 101 13 [1,4,0,3,8,0,12,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step376571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376572⟩, True.intro⟩, True.intro⟩, step376573⟩, True.intro⟩, True.intro⟩, step376574⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376575 : Forces 13 101 14 [1,4,0,3,8,0,0,6,12,10,7,2] [13] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step376576 : Forces 13 101 14 [1,4,13,3,8,0,0,6,12,10,7,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step417966 : Forces 13 101 15 [1,4,0,3,8,13,0,6,12,10,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step417967 : Forces 13 101 15 [1,4,14,3,8,13,0,6,12,10,7,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step417968 : Forces 13 101 15 [1,4,0,3,8,13,14,6,12,10,7,2] [] Required := by
  refine collision 4 7 7 11 35 ?_
  decide +kernel

theorem step376577 : Forces 13 101 14 [1,4,0,3,8,13,0,6,12,10,7,2] [] Required := by
  refine splitGap ?_ step417966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417967⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417968⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376578 : Forces 13 101 14 [1,4,0,3,8,0,13,6,12,10,7,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step302275 : Forces 13 101 13 [1,4,0,3,8,0,0,6,12,10,7,2] [] Required := by
  refine splitGap ?_ step376575 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376576⟩, True.intro⟩, True.intro⟩, step376577⟩, step376578⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209977 : Forces 13 101 12 [1,4,0,3,8,0,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step302271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302272⟩, True.intro⟩, True.intro⟩, step302273⟩, step302274⟩, True.intro⟩, step302275⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134001 : Forces 13 101 11 [1,4,0,3,8,0,0,6,0,10,7,2] [] Required := by
  refine advance 3 5 ?_ step209977
  decide +kernel

theorem step74296 : Forces 13 101 10 [1,4,0,3,8,0,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step133996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step133997⟩, True.intro⟩, True.intro⟩, step133998⟩, step133999⟩, True.intro⟩, step134000⟩, step134001⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34797 : Forces 13 101 9 [1,4,0,3,8,0,0,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step74296
  decide +kernel

theorem step134002 : Forces 13 101 11 [1,4,0,3,0,8,0,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134003 : Forces 13 101 11 [1,4,10,3,0,8,0,6,0,0,7,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step209978 : Forces 13 101 12 [1,4,0,3,10,8,0,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step209979 : Forces 13 101 12 [1,4,11,3,10,8,0,6,0,0,7,2] [] Required := by
  refine collision 1 4 4 6 18 ?_
  decide +kernel

theorem step302276 : Forces 13 101 13 [1,4,0,3,10,8,11,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step302277 : Forces 13 101 13 [1,4,12,3,10,8,11,6,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step302278 : Forces 13 101 13 [1,4,0,3,10,8,11,6,12,0,7,2] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step302279 : Forces 13 101 13 [1,4,0,3,10,8,11,6,0,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step209980 : Forces 13 101 12 [1,4,0,3,10,8,11,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step302276 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302277⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302278⟩, step302279⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302280 : Forces 13 101 13 [1,4,0,3,10,8,0,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step302281 : Forces 13 101 13 [1,4,12,3,10,8,0,6,11,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step302282 : Forces 13 101 13 [1,4,0,3,10,8,12,6,11,0,7,2] [] Required := by
  refine collision 4 6 6 8 18 ?_
  decide +kernel

theorem step302283 : Forces 13 101 13 [1,4,0,3,10,8,0,6,11,12,7,2] [] Required := by
  refine collision 3 6 9 12 21 ?_
  decide +kernel

theorem step209981 : Forces 13 101 12 [1,4,0,3,10,8,0,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step302280 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302281⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302282⟩, True.intro⟩, True.intro⟩, step302283⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209982 : Forces 13 101 12 [1,4,0,3,10,8,0,6,0,11,7,2] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step134004 : Forces 13 101 11 [1,4,0,3,10,8,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step209978 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209979⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209980⟩, True.intro⟩, step209981⟩, step209982⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209983 : Forces 13 101 12 [1,4,0,3,0,8,10,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step209984 : Forces 13 101 12 [1,4,11,3,0,8,10,6,0,0,7,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step302284 : Forces 13 101 13 [1,4,0,3,11,8,10,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step302285 : Forces 13 101 13 [1,4,12,3,11,8,10,6,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step302286 : Forces 13 101 13 [1,4,0,3,11,8,10,6,12,0,7,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step302287 : Forces 13 101 13 [1,4,0,3,11,8,10,6,0,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step209985 : Forces 13 101 12 [1,4,0,3,11,8,10,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step302284 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302285⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302286⟩, step302287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302288 : Forces 13 101 13 [1,4,0,3,0,8,10,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302289 : Forces 13 101 13 [1,4,12,3,0,8,10,6,11,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step302290 : Forces 13 101 13 [1,4,0,3,12,8,10,6,11,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step376579 : Forces 13 101 14 [1,4,0,3,0,8,10,6,11,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step376580 : Forces 13 101 14 [1,4,13,3,0,8,10,6,11,12,7,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step376581 : Forces 13 101 14 [1,4,0,3,13,8,10,6,11,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step302291 : Forces 13 101 13 [1,4,0,3,0,8,10,6,11,12,7,2] [] Required := by
  refine splitGap ?_ step376579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376580⟩, True.intro⟩, step376581⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209986 : Forces 13 101 12 [1,4,0,3,0,8,10,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step302288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302289⟩, True.intro⟩, step302290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302291⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209987 : Forces 13 101 12 [1,4,0,3,0,8,10,6,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step134005 : Forces 13 101 11 [1,4,0,3,0,8,10,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step209983 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209984⟩, True.intro⟩, step209985⟩, True.intro⟩, True.intro⟩, True.intro⟩, step209986⟩, step209987⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209988 : Forces 13 101 12 [1,4,0,3,0,8,0,6,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step209989 : Forces 13 101 12 [1,4,11,3,0,8,0,6,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step302292 : Forces 13 101 13 [1,4,0,3,11,8,0,6,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step302293 : Forces 13 101 13 [1,4,12,3,11,8,0,6,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step302294 : Forces 13 101 13 [1,4,0,3,11,8,12,6,10,0,7,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520528e34618830c2),(667,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step302295 : Forces 13 101 13 [1,4,0,3,11,8,0,6,10,12,7,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step209990 : Forces 13 101 12 [1,4,0,3,11,8,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step302292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302293⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302294⟩, True.intro⟩, True.intro⟩, step302295⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302296 : Forces 13 101 13 [1,4,0,3,0,8,11,6,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302297 : Forces 13 101 13 [1,4,12,3,0,8,11,6,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step302298 : Forces 13 101 13 [1,4,0,3,12,8,11,6,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step302299 : Forces 13 101 13 [1,4,0,3,0,8,11,6,10,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step209991 : Forces 13 101 12 [1,4,0,3,0,8,11,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step302296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302297⟩, True.intro⟩, step302298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302299⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302300 : Forces 13 101 13 [1,4,0,3,0,8,0,6,10,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step302301 : Forces 13 101 13 [1,4,12,3,0,8,0,6,10,11,7,2] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step302302 : Forces 13 101 13 [1,4,0,3,12,8,0,6,10,11,7,2] [] Required := by
  refine collision 4 6 9 12 20 ?_
  decide +kernel

theorem step302303 : Forces 13 101 13 [1,4,0,3,0,8,12,6,10,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step209992 : Forces 13 101 12 [1,4,0,3,0,8,0,6,10,11,7,2] [] Required := by
  refine splitGap ?_ step302300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302301⟩, True.intro⟩, step302302⟩, True.intro⟩, step302303⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134006 : Forces 13 101 11 [1,4,0,3,0,8,0,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step209988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209989⟩, True.intro⟩, step209990⟩, True.intro⟩, step209991⟩, True.intro⟩, True.intro⟩, step209992⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step209993 : Forces 13 101 12 [1,4,0,3,0,8,0,6,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step209994 : Forces 13 101 12 [1,4,11,3,0,8,0,6,0,10,7,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step209995 : Forces 13 101 12 [1,4,0,3,11,8,0,6,0,10,7,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step209996 : Forces 13 101 12 [1,4,0,3,0,8,11,6,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step209997 : Forces 13 101 12 [1,4,0,3,0,8,0,6,11,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step134007 : Forces 13 101 11 [1,4,0,3,0,8,0,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step209993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209994⟩, True.intro⟩, step209995⟩, True.intro⟩, step209996⟩, True.intro⟩, step209997⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74297 : Forces 13 101 10 [1,4,0,3,0,8,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step134002 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134003⟩, True.intro⟩, step134004⟩, True.intro⟩, step134005⟩, True.intro⟩, step134006⟩, step134007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34798 : Forces 13 101 9 [1,4,0,3,0,8,0,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step74297
  decide +kernel

theorem step134008 : Forces 13 101 11 [1,4,0,3,0,0,8,6,0,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step134009 : Forces 13 101 11 [1,4,10,3,0,0,8,6,0,0,7,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step209998 : Forces 13 101 12 [1,4,0,3,10,0,8,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step209999 : Forces 13 101 12 [1,4,11,3,10,0,8,6,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step302304 : Forces 13 101 13 [1,4,0,3,10,11,8,6,0,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step302305 : Forces 13 101 13 [1,4,12,3,10,11,8,6,0,0,7,2] [] Required := by
  refine collision 2 5 5 8 25 ?_
  decide +kernel

theorem step302306 : Forces 13 101 13 [1,4,0,3,10,11,8,6,12,0,7,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e2c518828c2)] ?_
  decide +kernel

theorem step302307 : Forces 13 101 13 [1,4,0,3,10,11,8,6,0,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step210000 : Forces 13 101 12 [1,4,0,3,10,11,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step302304 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302306⟩, step302307⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302308 : Forces 13 101 13 [1,4,0,3,10,0,8,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step302309 : Forces 13 101 13 [1,4,12,3,10,0,8,6,11,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step302310 : Forces 13 101 13 [1,4,0,3,10,12,8,6,11,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step302311 : Forces 13 101 13 [1,4,0,3,10,0,8,6,11,12,7,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step210001 : Forces 13 101 12 [1,4,0,3,10,0,8,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step302308 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302309⟩, True.intro⟩, True.intro⟩, step302310⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302312 : Forces 13 101 13 [1,4,0,3,10,0,8,6,0,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step302313 : Forces 13 101 13 [1,4,12,3,10,0,8,6,0,11,7,2] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step302314 : Forces 13 101 13 [1,4,0,3,10,12,8,6,0,11,7,2] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step302315 : Forces 13 101 13 [1,4,0,3,10,0,8,6,12,11,7,2] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step210002 : Forces 13 101 12 [1,4,0,3,10,0,8,6,0,11,7,2] [] Required := by
  refine splitGap ?_ step302312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302313⟩, True.intro⟩, True.intro⟩, step302314⟩, True.intro⟩, True.intro⟩, step302315⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134010 : Forces 13 101 11 [1,4,0,3,10,0,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step209998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step209999⟩, True.intro⟩, True.intro⟩, step210000⟩, True.intro⟩, True.intro⟩, step210001⟩, step210002⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210003 : Forces 13 101 12 [1,4,0,3,0,10,8,6,0,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step210004 : Forces 13 101 12 [1,4,11,3,0,10,8,6,0,0,7,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step210005 : Forces 13 101 12 [1,4,0,3,11,10,8,6,0,0,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step302316 : Forces 13 101 13 [1,4,0,3,0,10,8,6,11,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302317 : Forces 13 101 13 [1,4,12,3,0,10,8,6,11,0,7,2] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step302318 : Forces 13 101 13 [1,4,0,3,12,10,8,6,11,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step376582 : Forces 13 101 14 [1,4,0,3,0,10,8,6,11,12,7,2] [13] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step376583 : Forces 13 101 14 [1,4,13,3,0,10,8,6,11,12,7,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step376584 : Forces 13 101 14 [1,4,0,3,13,10,8,6,11,12,7,2] [] Required := by
  refine collision 4 6 8 10 23 ?_
  decide +kernel

theorem step302319 : Forces 13 101 13 [1,4,0,3,0,10,8,6,11,12,7,2] [] Required := by
  refine splitGap ?_ step376582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376583⟩, True.intro⟩, step376584⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210006 : Forces 13 101 12 [1,4,0,3,0,10,8,6,11,0,7,2] [] Required := by
  refine splitGap ?_ step302316 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302317⟩, True.intro⟩, step302318⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210007 : Forces 13 101 12 [1,4,0,3,0,10,8,6,0,11,7,2] [] Required := by
  refine collision 5 7 9 11 18 ?_
  decide +kernel

theorem step134011 : Forces 13 101 11 [1,4,0,3,0,10,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step210003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210004⟩, True.intro⟩, step210005⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210006⟩, step210007⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210008 : Forces 13 101 12 [1,4,0,3,0,0,8,6,10,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step210009 : Forces 13 101 12 [1,4,11,3,0,0,8,6,10,0,7,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step210010 : Forces 13 101 12 [1,4,0,3,11,0,8,6,10,0,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step302320 : Forces 13 101 13 [1,4,0,3,0,11,8,6,10,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302321 : Forces 13 101 13 [1,4,12,3,0,11,8,6,10,0,7,2] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step302322 : Forces 13 101 13 [1,4,0,3,12,11,8,6,10,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step302323 : Forces 13 101 13 [1,4,0,3,0,11,8,6,10,12,7,2] [] Required := by
  refine collision 5 7 9 11 19 ?_
  decide +kernel

theorem step210011 : Forces 13 101 12 [1,4,0,3,0,11,8,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step302320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302321⟩, True.intro⟩, step302322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302323⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210012 : Forces 13 101 12 [1,4,0,3,0,0,8,6,10,11,7,2] [] Required := by
  refine priced 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step134012 : Forces 13 101 11 [1,4,0,3,0,0,8,6,10,0,7,2] [] Required := by
  refine splitGap ?_ step210008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210009⟩, True.intro⟩, step210010⟩, step210011⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210012⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210013 : Forces 13 101 12 [1,4,0,3,0,0,8,6,0,10,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step210014 : Forces 13 101 12 [1,4,11,3,0,0,8,6,0,10,7,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step210015 : Forces 13 101 12 [1,4,0,3,11,0,8,6,0,10,7,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step210016 : Forces 13 101 12 [1,4,0,3,0,11,8,6,0,10,7,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step210017 : Forces 13 101 12 [1,4,0,3,0,0,8,6,11,10,7,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step134013 : Forces 13 101 11 [1,4,0,3,0,0,8,6,0,10,7,2] [] Required := by
  refine splitGap ?_ step210013 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210014⟩, True.intro⟩, step210015⟩, step210016⟩, True.intro⟩, True.intro⟩, step210017⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74298 : Forces 13 101 10 [1,4,0,3,0,0,8,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step134008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134009⟩, True.intro⟩, step134010⟩, step134011⟩, True.intro⟩, True.intro⟩, step134012⟩, step134013⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34799 : Forces 13 101 9 [1,4,0,3,0,0,8,6,0,0,7,2] [] Required := by
  refine advance 10 12 ?_ step74298
  decide +kernel

theorem step134014 : Forces 13 101 11 [1,4,0,3,0,0,0,6,8,0,7,2] [10] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step134015 : Forces 13 101 11 [1,4,10,3,0,0,0,6,8,0,7,2] [] Required := by
  refine collision 1 3 7 9 14 ?_
  decide +kernel

theorem step210018 : Forces 13 101 12 [1,4,0,3,10,0,0,6,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step210019 : Forces 13 101 12 [1,4,11,3,10,0,0,6,8,0,7,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step302324 : Forces 13 101 13 [1,4,0,3,10,11,0,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step302325 : Forces 13 101 13 [1,4,12,3,10,11,0,6,8,0,7,2] [] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step302326 : Forces 13 101 13 [1,4,0,3,10,11,12,6,8,0,7,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520528e34618830c2),(667,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step302327 : Forces 13 101 13 [1,4,0,3,10,11,0,6,8,12,7,2] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step210020 : Forces 13 101 12 [1,4,0,3,10,11,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step302324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302325⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302326⟩, True.intro⟩, True.intro⟩, step302327⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302328 : Forces 13 101 13 [1,4,0,3,10,0,11,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step302329 : Forces 13 101 13 [1,4,12,3,10,0,11,6,8,0,7,2] [] Required := by
  refine collision 2 5 6 9 25 ?_
  decide +kernel

theorem step302330 : Forces 13 101 13 [1,4,0,3,10,12,11,6,8,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step302331 : Forces 13 101 13 [1,4,0,3,10,0,11,6,8,12,7,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step210021 : Forces 13 101 12 [1,4,0,3,10,0,11,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step302328 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302329⟩, True.intro⟩, True.intro⟩, step302330⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302331⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210022 : Forces 13 101 12 [1,4,0,3,10,0,0,6,8,11,7,2] [] Required := by
  refine priced 9 [(1,p 0x154c731439882c518828c2)] ?_
  decide +kernel

theorem step134016 : Forces 13 101 11 [1,4,0,3,10,0,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step210018 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210019⟩, True.intro⟩, True.intro⟩, step210020⟩, step210021⟩, True.intro⟩, True.intro⟩, step210022⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210023 : Forces 13 101 12 [1,4,0,3,0,10,0,6,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210024 : Forces 13 101 12 [1,4,11,3,0,10,0,6,8,0,7,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step210025 : Forces 13 101 12 [1,4,0,3,11,10,0,6,8,0,7,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step302332 : Forces 13 101 13 [1,4,0,3,0,10,11,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302333 : Forces 13 101 13 [1,4,12,3,0,10,11,6,8,0,7,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step302334 : Forces 13 101 13 [1,4,0,3,12,10,11,6,8,0,7,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step302335 : Forces 13 101 13 [1,4,0,3,0,10,11,6,8,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step210026 : Forces 13 101 12 [1,4,0,3,0,10,11,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step302332 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302333⟩, True.intro⟩, step302334⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302335⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302336 : Forces 13 101 13 [1,4,0,3,0,10,0,6,8,11,7,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step302337 : Forces 13 101 13 [1,4,12,3,0,10,0,6,8,11,7,2] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step302338 : Forces 13 101 13 [1,4,0,3,12,10,0,6,8,11,7,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step302339 : Forces 13 101 13 [1,4,0,3,0,10,12,6,8,11,7,2] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step210027 : Forces 13 101 12 [1,4,0,3,0,10,0,6,8,11,7,2] [] Required := by
  refine splitGap ?_ step302336 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302337⟩, True.intro⟩, step302338⟩, True.intro⟩, step302339⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134017 : Forces 13 101 11 [1,4,0,3,0,10,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step210023 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210024⟩, True.intro⟩, step210025⟩, True.intro⟩, step210026⟩, True.intro⟩, True.intro⟩, step210027⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210028 : Forces 13 101 12 [1,4,0,3,0,0,10,6,8,0,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step210029 : Forces 13 101 12 [1,4,11,3,0,0,10,6,8,0,7,2] [] Required := by
  refine collision 2 4 7 9 14 ?_
  decide +kernel

theorem step210030 : Forces 13 101 12 [1,4,0,3,11,0,10,6,8,0,7,2] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step302340 : Forces 13 101 13 [1,4,0,3,0,11,10,6,8,0,7,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step302341 : Forces 13 101 13 [1,4,12,3,0,11,10,6,8,0,7,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step302342 : Forces 13 101 13 [1,4,0,3,12,11,10,6,8,0,7,2] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step302343 : Forces 13 101 13 [1,4,0,3,0,11,10,6,8,12,7,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step210031 : Forces 13 101 12 [1,4,0,3,0,11,10,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step302340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302341⟩, True.intro⟩, step302342⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302343⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210032 : Forces 13 101 12 [1,4,0,3,0,0,10,6,8,11,7,2] [] Required := by
  refine priced 6 [(1,p 0x89e314824418820c2)] ?_
  decide +kernel

theorem step134018 : Forces 13 101 11 [1,4,0,3,0,0,10,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step210028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210029⟩, True.intro⟩, step210030⟩, step210031⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210032⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134019 : Forces 13 101 11 [1,4,0,3,0,0,0,6,8,10,7,2] [] Required := by
  refine priced 6 [(1,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step74299 : Forces 13 101 10 [1,4,0,3,0,0,0,6,8,0,7,2] [] Required := by
  refine splitGap ?_ step134014 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134015⟩, True.intro⟩, step134016⟩, step134017⟩, step134018⟩, True.intro⟩, True.intro⟩, step134019⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34800 : Forces 13 101 9 [1,4,0,3,0,0,0,6,8,0,7,2] [] Required := by
  refine advance 10 12 ?_ step74299
  decide +kernel

theorem step134020 : Forces 13 101 11 [1,4,0,3,0,0,0,6,0,8,7,2] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step134021 : Forces 13 101 11 [1,4,10,3,0,0,0,6,0,8,7,2] [] Required := by
  refine collision 1 4 9 12 17 ?_
  decide +kernel

theorem step210033 : Forces 13 101 12 [1,4,0,3,10,0,0,6,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step210034 : Forces 13 101 12 [1,4,11,3,10,0,0,6,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step302344 : Forces 13 101 13 [1,4,0,3,10,11,0,6,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step302345 : Forces 13 101 13 [1,4,12,3,10,11,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step417969 : Forces 13 101 15 [1,4,0,3,10,11,12,6,0,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step417970 : Forces 13 101 15 [1,4,14,3,10,11,12,6,0,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step417971 : Forces 13 101 15 [1,4,0,3,10,11,12,6,14,8,7,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step376585 : Forces 13 101 14 [1,4,0,3,10,11,12,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step417969 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417970⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417971⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302346 : Forces 13 101 13 [1,4,0,3,10,11,12,6,0,8,7,2] [] Required := by
  refine advance 3 5 ?_ step376585
  decide +kernel

theorem step417972 : Forces 13 101 15 [1,4,0,3,10,11,0,6,12,8,7,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step417973 : Forces 13 101 15 [1,4,14,3,10,11,0,6,12,8,7,2] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step417974 : Forces 13 101 15 [1,4,0,3,10,11,14,6,12,8,7,2] [] Required := by
  refine collision 6 8 8 10 20 ?_
  decide +kernel

theorem step376586 : Forces 13 101 14 [1,4,0,3,10,11,0,6,12,8,7,2] [] Required := by
  refine splitGap ?_ step417972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step417973⟩, True.intro⟩, True.intro⟩, True.intro⟩, step417974⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302347 : Forces 13 101 13 [1,4,0,3,10,11,0,6,12,8,7,2] [] Required := by
  refine advance 3 5 ?_ step376586
  decide +kernel

theorem step210035 : Forces 13 101 12 [1,4,0,3,10,11,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step302344 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302345⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302346⟩, True.intro⟩, step302347⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210036 : Forces 13 101 12 [1,4,0,3,10,0,11,6,0,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step210037 : Forces 13 101 12 [1,4,0,3,10,0,0,6,11,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step134022 : Forces 13 101 11 [1,4,0,3,10,0,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step210033 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210034⟩, True.intro⟩, True.intro⟩, step210035⟩, step210036⟩, True.intro⟩, step210037⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210038 : Forces 13 101 12 [1,4,0,3,0,10,0,6,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210039 : Forces 13 101 12 [1,4,11,3,0,10,0,6,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step302348 : Forces 13 101 13 [1,4,0,3,11,10,0,6,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step302349 : Forces 13 101 13 [1,4,12,3,11,10,0,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step376587 : Forces 13 101 14 [1,4,0,3,11,10,12,6,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step376588 : Forces 13 101 14 [1,4,13,3,11,10,12,6,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step376589 : Forces 13 101 14 [1,4,0,3,11,10,12,6,13,8,7,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step302350 : Forces 13 101 13 [1,4,0,3,11,10,12,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step376587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376588⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step376590 : Forces 13 101 14 [1,4,0,3,11,10,0,6,12,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step376591 : Forces 13 101 14 [1,4,13,3,11,10,0,6,12,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step376592 : Forces 13 101 14 [1,4,0,3,11,10,13,6,12,8,7,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step302351 : Forces 13 101 13 [1,4,0,3,11,10,0,6,12,8,7,2] [] Required := by
  refine splitGap ?_ step376590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376591⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376592⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210040 : Forces 13 101 12 [1,4,0,3,11,10,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step302348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302349⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302350⟩, True.intro⟩, step302351⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210041 : Forces 13 101 12 [1,4,0,3,0,10,11,6,0,8,7,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step210042 : Forces 13 101 12 [1,4,0,3,0,10,0,6,11,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step134023 : Forces 13 101 11 [1,4,0,3,0,10,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step210038 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210039⟩, True.intro⟩, step210040⟩, True.intro⟩, step210041⟩, True.intro⟩, step210042⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210043 : Forces 13 101 12 [1,4,0,3,0,0,10,6,0,8,7,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step210044 : Forces 13 101 12 [1,4,11,3,0,0,10,6,0,8,7,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step302352 : Forces 13 101 13 [1,4,0,3,11,0,10,6,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step302353 : Forces 13 101 13 [1,4,12,3,11,0,10,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step376593 : Forces 13 101 14 [1,4,0,3,11,12,10,6,0,8,7,2] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step376594 : Forces 13 101 14 [1,4,13,3,11,12,10,6,0,8,7,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step376595 : Forces 13 101 14 [1,4,0,3,11,12,10,6,13,8,7,2] [] Required := by
  refine collision 5 8 8 11 28 ?_
  decide +kernel

theorem step302354 : Forces 13 101 13 [1,4,0,3,11,12,10,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step376593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step376594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step376595⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302355 : Forces 13 101 13 [1,4,0,3,11,0,10,6,12,8,7,2] [] Required := by
  refine priced 10000 [(556,p 0x4c831441882c518828c2),(555,p 0x44831439882c518828c2)] ?_
  decide +kernel

theorem step210045 : Forces 13 101 12 [1,4,0,3,11,0,10,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step302352 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302353⟩, True.intro⟩, True.intro⟩, step302354⟩, True.intro⟩, True.intro⟩, step302355⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step302356 : Forces 13 101 13 [1,4,0,3,0,11,10,6,0,8,7,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step302357 : Forces 13 101 13 [1,4,12,3,0,11,10,6,0,8,7,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step302358 : Forces 13 101 13 [1,4,0,3,12,11,10,6,0,8,7,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step302359 : Forces 13 101 13 [1,4,0,3,0,11,10,6,12,8,7,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step210046 : Forces 13 101 12 [1,4,0,3,0,11,10,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step302356 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step302357⟩, True.intro⟩, step302358⟩, True.intro⟩, True.intro⟩, True.intro⟩, step302359⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210047 : Forces 13 101 12 [1,4,0,3,0,0,10,6,11,8,7,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step134024 : Forces 13 101 11 [1,4,0,3,0,0,10,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step210043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210044⟩, True.intro⟩, step210045⟩, step210046⟩, True.intro⟩, True.intro⟩, step210047⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134025 : Forces 13 101 11 [1,4,0,3,0,0,0,6,10,8,7,2] [] Required := by
  refine priced 6 [(1,p 0x2689e314824418820c2)] ?_
  decide +kernel

theorem step74300 : Forces 13 101 10 [1,4,0,3,0,0,0,6,0,8,7,2] [] Required := by
  refine splitGap ?_ step134020 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134021⟩, True.intro⟩, step134022⟩, step134023⟩, step134024⟩, True.intro⟩, step134025⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step34801 : Forces 13 101 9 [1,4,0,3,0,0,0,6,0,8,7,2] [] Required := by
  refine advance 10 12 ?_ step74300
  decide +kernel

theorem step15491 : Forces 13 101 8 [1,4,0,3,0,0,0,6,0,0,7,2] [] Required := by
  refine splitGap ?_ step34795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step34796⟩, True.intro⟩, step34797⟩, step34798⟩, step34799⟩, True.intro⟩, step34800⟩, step34801⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15492 : Forces 13 101 8 [1,4,0,3,0,0,0,0,6,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca69a239482c518828c2),(1,p 0x1964c5249a689e314824418820c2),(1,p 0x64c5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step15493 : Forces 13 101 8 [1,4,7,3,0,0,0,0,6,0,0,2] [] Required := by
  refine priced 10000 [(238,p 0xcb2629255344f1ca40e51862883142),(476,p 0xcb2629255344d18a40a51852882942),(715,p 0x1964a5249a279a2948),(714,p 0x65529492679e294a),(714,p 0x19294a2679e294a)] ?_
  decide +kernel

theorem step15494 : Forces 13 101 8 [1,4,0,3,7,0,0,0,6,0,0,2] [] Required := by
  refine priced 10001 [(556,p 0xcb262926534c831439882c518828c2),(555,p 0xcb2629255344731439882c518828c2),(1111,p 0x64a52889e318c)] ?_
  decide +kernel

end Pure13L101
