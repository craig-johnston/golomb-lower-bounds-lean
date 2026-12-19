import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step123872 : Forces 13 101 11 [1,3,0,5,7,0,0,9,0,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step123873 : Forces 13 101 11 [1,3,10,5,7,0,0,9,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step197564 : Forces 13 101 12 [1,3,0,5,7,10,0,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step197565 : Forces 13 101 12 [1,3,11,5,7,10,0,9,0,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step367235 : Forces 13 101 14 [1,3,0,5,7,10,11,9,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step367236 : Forces 13 101 14 [1,3,13,5,7,10,11,9,0,0,6,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step367237 : Forces 13 101 14 [1,3,0,5,7,10,11,9,13,0,6,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step367238 : Forces 13 101 14 [1,3,0,5,7,10,11,9,0,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step286975 : Forces 13 101 13 [1,3,0,5,7,10,11,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step367235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367236⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367237⟩, step367238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197566 : Forces 13 101 12 [1,3,0,5,7,10,11,9,0,0,6,2] [] Required := by
  refine advance 3 5 ?_ step286975
  decide +kernel

theorem step367239 : Forces 13 101 14 [1,3,0,5,7,10,0,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step367240 : Forces 13 101 14 [1,3,13,5,7,10,0,9,11,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step367241 : Forces 13 101 14 [1,3,0,5,7,10,13,9,11,0,6,2] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step413279 : Forces 13 101 15 [1,3,0,5,7,10,0,9,11,13,6,2] [14] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step413280 : Forces 13 101 15 [1,3,14,5,7,10,0,9,11,13,6,2] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step413281 : Forces 13 101 15 [1,3,0,5,7,10,14,9,11,13,6,2] [] Required := by
  refine collision 5 7 8 10 24 ?_
  decide +kernel

theorem step367242 : Forces 13 101 14 [1,3,0,5,7,10,0,9,11,13,6,2] [] Required := by
  refine splitGap ?_ step413279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413280⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413281⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286976 : Forces 13 101 13 [1,3,0,5,7,10,0,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step367239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367240⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367241⟩, True.intro⟩, True.intro⟩, step367242⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197567 : Forces 13 101 12 [1,3,0,5,7,10,0,9,11,0,6,2] [] Required := by
  refine advance 3 5 ?_ step286976
  decide +kernel

theorem step197568 : Forces 13 101 12 [1,3,0,5,7,10,0,9,0,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step123874 : Forces 13 101 11 [1,3,0,5,7,10,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step197564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197565⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197566⟩, True.intro⟩, step197567⟩, step197568⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197569 : Forces 13 101 12 [1,3,0,5,7,0,10,9,0,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step197570 : Forces 13 101 12 [1,3,11,5,7,0,10,9,0,0,6,2] [] Required := by
  refine collision 1 4 6 8 19 ?_
  decide +kernel

theorem step367243 : Forces 13 101 14 [1,3,0,5,7,11,10,9,0,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step367244 : Forces 13 101 14 [1,3,13,5,7,11,10,9,0,0,6,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step413282 : Forces 13 101 15 [1,3,0,5,7,11,10,9,13,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413283 : Forces 13 101 15 [1,3,14,5,7,11,10,9,13,0,6,2] [] Required := by
  refine collision 1 4 7 9 22 ?_
  decide +kernel

theorem step413284 : Forces 13 101 15 [1,3,0,5,7,11,10,9,13,14,6,2] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step367245 : Forces 13 101 14 [1,3,0,5,7,11,10,9,13,0,6,2] [] Required := by
  refine splitGap ?_ step413282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413283⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413284⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367246 : Forces 13 101 14 [1,3,0,5,7,11,10,9,0,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step286977 : Forces 13 101 13 [1,3,0,5,7,11,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step367243 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367244⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367245⟩, step367246⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197571 : Forces 13 101 12 [1,3,0,5,7,11,10,9,0,0,6,2] [] Required := by
  refine advance 3 5 ?_ step286977
  decide +kernel

theorem step367247 : Forces 13 101 14 [1,3,0,5,7,0,10,9,11,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step367248 : Forces 13 101 14 [1,3,13,5,7,0,10,9,11,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x3262924473143188)] ?_
  decide +kernel

theorem step367249 : Forces 13 101 14 [1,3,0,5,7,13,10,9,11,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step367250 : Forces 13 101 14 [1,3,0,5,7,0,10,9,11,13,6,2] [] Required := by
  refine collision 6 8 9 11 19 ?_
  decide +kernel

theorem step286978 : Forces 13 101 13 [1,3,0,5,7,0,10,9,11,0,6,2] [] Required := by
  refine splitGap ?_ step367247 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367248⟩, True.intro⟩, True.intro⟩, step367249⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367250⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197572 : Forces 13 101 12 [1,3,0,5,7,0,10,9,11,0,6,2] [] Required := by
  refine advance 3 5 ?_ step286978
  decide +kernel

theorem step197573 : Forces 13 101 12 [1,3,0,5,7,0,10,9,0,11,6,2] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step123875 : Forces 13 101 11 [1,3,0,5,7,0,10,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step197569 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197570⟩, True.intro⟩, True.intro⟩, step197571⟩, True.intro⟩, True.intro⟩, step197572⟩, step197573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197574 : Forces 13 101 12 [1,3,0,5,7,0,0,9,10,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step197575 : Forces 13 101 12 [1,3,11,5,7,0,0,9,10,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step367251 : Forces 13 101 14 [1,3,0,5,7,11,0,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step367252 : Forces 13 101 14 [1,3,13,5,7,11,0,9,10,0,6,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step413285 : Forces 13 101 15 [1,3,0,5,7,11,13,9,10,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413286 : Forces 13 101 15 [1,3,14,5,7,11,13,9,10,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step413287 : Forces 13 101 15 [1,3,0,5,7,11,13,9,10,14,6,2] [] Required := by
  refine collision 6 8 9 12 22 ?_
  decide +kernel

theorem step367253 : Forces 13 101 14 [1,3,0,5,7,11,13,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step413285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413287⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367254 : Forces 13 101 14 [1,3,0,5,7,11,0,9,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step286979 : Forces 13 101 13 [1,3,0,5,7,11,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step367251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367253⟩, True.intro⟩, True.intro⟩, step367254⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197576 : Forces 13 101 12 [1,3,0,5,7,11,0,9,10,0,6,2] [] Required := by
  refine advance 3 5 ?_ step286979
  decide +kernel

theorem step367255 : Forces 13 101 14 [1,3,0,5,7,0,11,9,10,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step367256 : Forces 13 101 14 [1,3,13,5,7,0,11,9,10,0,6,2] [] Required := by
  refine priced 6 [(1,p 0x3262924473143188)] ?_
  decide +kernel

theorem step367257 : Forces 13 101 14 [1,3,0,5,7,13,11,9,10,0,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step367258 : Forces 13 101 14 [1,3,0,5,7,0,11,9,10,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step286980 : Forces 13 101 13 [1,3,0,5,7,0,11,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step367255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367256⟩, True.intro⟩, True.intro⟩, step367257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367258⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197577 : Forces 13 101 12 [1,3,0,5,7,0,11,9,10,0,6,2] [] Required := by
  refine advance 3 5 ?_ step286980
  decide +kernel

theorem step197578 : Forces 13 101 12 [1,3,0,5,7,0,0,9,10,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step123876 : Forces 13 101 11 [1,3,0,5,7,0,0,9,10,0,6,2] [] Required := by
  refine splitGap ?_ step197574 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197575⟩, True.intro⟩, True.intro⟩, step197576⟩, step197577⟩, True.intro⟩, True.intro⟩, step197578⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197579 : Forces 13 101 12 [1,3,0,5,7,0,0,9,0,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step197580 : Forces 13 101 12 [1,3,11,5,7,0,0,9,0,10,6,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step197581 : Forces 13 101 12 [1,3,0,5,7,11,0,9,0,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step367259 : Forces 13 101 14 [1,3,0,5,7,0,11,9,0,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step367260 : Forces 13 101 14 [1,3,13,5,7,0,11,9,0,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step367261 : Forces 13 101 14 [1,3,0,5,7,13,11,9,0,10,6,2] [] Required := by
  refine collision 4 6 6 8 20 ?_
  decide +kernel

theorem step413288 : Forces 13 101 15 [1,3,0,5,7,0,11,9,13,10,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413289 : Forces 13 101 15 [1,3,14,5,7,0,11,9,13,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step413290 : Forces 13 101 15 [1,3,0,5,7,14,11,9,13,10,6,2] [] Required := by
  refine collision 4 7 7 10 32 ?_
  decide +kernel

theorem step367262 : Forces 13 101 14 [1,3,0,5,7,0,11,9,13,10,6,2] [] Required := by
  refine splitGap ?_ step413288 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413289⟩, True.intro⟩, True.intro⟩, step413290⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286981 : Forces 13 101 13 [1,3,0,5,7,0,11,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step367259 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367260⟩, True.intro⟩, True.intro⟩, step367261⟩, True.intro⟩, True.intro⟩, step367262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197582 : Forces 13 101 12 [1,3,0,5,7,0,11,9,0,10,6,2] [] Required := by
  refine advance 3 5 ?_ step286981
  decide +kernel

theorem step367263 : Forces 13 101 14 [1,3,0,5,7,0,0,9,11,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step367264 : Forces 13 101 14 [1,3,13,5,7,0,0,9,11,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step367265 : Forces 13 101 14 [1,3,0,5,7,13,0,9,11,10,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step413291 : Forces 13 101 15 [1,3,0,5,7,0,13,9,11,10,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413292 : Forces 13 101 15 [1,3,14,5,7,0,13,9,11,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step413293 : Forces 13 101 15 [1,3,0,5,7,14,13,9,11,10,6,2] [] Required := by
  refine collision 5 7 8 11 27 ?_
  decide +kernel

theorem step367266 : Forces 13 101 14 [1,3,0,5,7,0,13,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step413291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413292⟩, True.intro⟩, True.intro⟩, step413293⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286982 : Forces 13 101 13 [1,3,0,5,7,0,0,9,11,10,6,2] [] Required := by
  refine splitGap ?_ step367263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367264⟩, True.intro⟩, True.intro⟩, step367265⟩, step367266⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197583 : Forces 13 101 12 [1,3,0,5,7,0,0,9,11,10,6,2] [] Required := by
  refine advance 3 5 ?_ step286982
  decide +kernel

theorem step123877 : Forces 13 101 11 [1,3,0,5,7,0,0,9,0,10,6,2] [] Required := by
  refine splitGap ?_ step197579 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197580⟩, True.intro⟩, True.intro⟩, step197581⟩, step197582⟩, True.intro⟩, step197583⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67747 : Forces 13 101 10 [1,3,0,5,7,0,0,9,0,0,6,2] [] Required := by
  refine splitGap ?_ step123872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123873⟩, True.intro⟩, True.intro⟩, step123874⟩, step123875⟩, True.intro⟩, step123876⟩, step123877⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123878 : Forces 13 101 11 [1,3,0,5,7,0,0,0,9,0,6,2] [10] Required := by
  refine priced 18 [(1,p 0x3262926534c831439882c518828c2),(1,p 0x3262924d3447314318824418820c2),(1,p 0x314a2689e318a1c318818c2)] ?_
  decide +kernel

theorem step123879 : Forces 13 101 11 [1,3,10,5,7,0,0,0,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x3262926534c83143988),(1,p 0x3262924d34473143188),(1,p 0x314a2689e318a)] ?_
  decide +kernel

theorem step197584 : Forces 13 101 12 [1,3,0,5,7,10,0,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step197585 : Forces 13 101 12 [1,3,11,5,7,10,0,0,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step367267 : Forces 13 101 14 [1,3,0,5,7,10,11,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step367268 : Forces 13 101 14 [1,3,13,5,7,10,11,0,9,0,6,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step367269 : Forces 13 101 14 [1,3,0,5,7,10,11,13,9,0,6,2] [] Required := by
  refine collision 3 6 7 9 22 ?_
  decide +kernel

theorem step367270 : Forces 13 101 14 [1,3,0,5,7,10,11,0,9,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step286983 : Forces 13 101 13 [1,3,0,5,7,10,11,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step367267 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367269⟩, True.intro⟩, step367270⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197586 : Forces 13 101 12 [1,3,0,5,7,10,11,0,9,0,6,2] [] Required := by
  refine advance 3 5 ?_ step286983
  decide +kernel

theorem step367271 : Forces 13 101 14 [1,3,0,5,7,10,0,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step367272 : Forces 13 101 14 [1,3,13,5,7,10,0,11,9,0,6,2] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step413294 : Forces 13 101 15 [1,3,0,5,7,10,13,11,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413295 : Forces 13 101 15 [1,3,14,5,7,10,13,11,9,0,6,2] [] Required := by
  refine collision 0 4 5 7 23 ?_
  decide +kernel

theorem step413296 : Forces 13 101 15 [1,3,0,5,7,10,13,11,9,14,6,2] [] Required := by
  refine collision 3 6 9 12 22 ?_
  decide +kernel

theorem step367273 : Forces 13 101 14 [1,3,0,5,7,10,13,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step413294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413295⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413296⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367274 : Forces 13 101 14 [1,3,0,5,7,10,0,11,9,13,6,2] [] Required := by
  refine collision 3 6 8 10 22 ?_
  decide +kernel

theorem step286984 : Forces 13 101 13 [1,3,0,5,7,10,0,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step367271 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367272⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367273⟩, True.intro⟩, True.intro⟩, step367274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197587 : Forces 13 101 12 [1,3,0,5,7,10,0,11,9,0,6,2] [] Required := by
  refine advance 3 5 ?_ step286984
  decide +kernel

theorem step197588 : Forces 13 101 12 [1,3,0,5,7,10,0,0,9,11,6,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step123880 : Forces 13 101 11 [1,3,0,5,7,10,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step197584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197585⟩, True.intro⟩, True.intro⟩, True.intro⟩, step197586⟩, step197587⟩, True.intro⟩, step197588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197589 : Forces 13 101 12 [1,3,0,5,7,0,10,0,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step197590 : Forces 13 101 12 [1,3,11,5,7,0,10,0,9,0,6,2] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step367275 : Forces 13 101 14 [1,3,0,5,7,11,10,0,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step367276 : Forces 13 101 14 [1,3,13,5,7,11,10,0,9,0,6,2] [] Required := by
  refine collision 1 4 5 7 21 ?_
  decide +kernel

theorem step367277 : Forces 13 101 14 [1,3,0,5,7,11,10,13,9,0,6,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step367278 : Forces 13 101 14 [1,3,0,5,7,11,10,0,9,13,6,2] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step286985 : Forces 13 101 13 [1,3,0,5,7,11,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step367275 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367277⟩, True.intro⟩, step367278⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197591 : Forces 13 101 12 [1,3,0,5,7,11,10,0,9,0,6,2] [] Required := by
  refine advance 3 5 ?_ step286985
  decide +kernel

theorem step367279 : Forces 13 101 14 [1,3,0,5,7,0,10,11,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step367280 : Forces 13 101 14 [1,3,13,5,7,0,10,11,9,0,6,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step367281 : Forces 13 101 14 [1,3,0,5,7,13,10,11,9,0,6,2] [] Required := by
  refine collision 4 6 7 9 20 ?_
  decide +kernel

theorem step367282 : Forces 13 101 14 [1,3,0,5,7,0,10,11,9,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step286986 : Forces 13 101 13 [1,3,0,5,7,0,10,11,9,0,6,2] [] Required := by
  refine splitGap ?_ step367279 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367280⟩, True.intro⟩, True.intro⟩, step367281⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367282⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197592 : Forces 13 101 12 [1,3,0,5,7,0,10,11,9,0,6,2] [] Required := by
  refine advance 3 5 ?_ step286986
  decide +kernel

theorem step367283 : Forces 13 101 14 [1,3,0,5,7,0,10,0,9,11,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step367284 : Forces 13 101 14 [1,3,13,5,7,0,10,0,9,11,6,2] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step367285 : Forces 13 101 14 [1,3,0,5,7,13,10,0,9,11,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step413297 : Forces 13 101 15 [1,3,0,5,7,0,10,13,9,11,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413298 : Forces 13 101 15 [1,3,14,5,7,0,10,13,9,11,6,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step413299 : Forces 13 101 15 [1,3,0,5,7,14,10,13,9,11,6,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step367286 : Forces 13 101 14 [1,3,0,5,7,0,10,13,9,11,6,2] [] Required := by
  refine splitGap ?_ step413297 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413298⟩, True.intro⟩, True.intro⟩, step413299⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286987 : Forces 13 101 13 [1,3,0,5,7,0,10,0,9,11,6,2] [] Required := by
  refine splitGap ?_ step367283 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367284⟩, True.intro⟩, True.intro⟩, step367285⟩, True.intro⟩, step367286⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197593 : Forces 13 101 12 [1,3,0,5,7,0,10,0,9,11,6,2] [] Required := by
  refine advance 3 5 ?_ step286987
  decide +kernel

theorem step123881 : Forces 13 101 11 [1,3,0,5,7,0,10,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step197589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197590⟩, True.intro⟩, True.intro⟩, step197591⟩, True.intro⟩, step197592⟩, True.intro⟩, step197593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197594 : Forces 13 101 12 [1,3,0,5,7,0,0,10,9,0,6,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step197595 : Forces 13 101 12 [1,3,11,5,7,0,0,10,9,0,6,2] [] Required := by
  refine collision 1 4 7 9 19 ?_
  decide +kernel

theorem step367287 : Forces 13 101 14 [1,3,0,5,7,11,0,10,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step367288 : Forces 13 101 14 [1,3,13,5,7,11,0,10,9,0,6,2] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step367289 : Forces 13 101 14 [1,3,0,5,7,11,13,10,9,0,6,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step367290 : Forces 13 101 14 [1,3,0,5,7,11,0,10,9,13,6,2] [] Required := by
  refine collision 7 9 9 11 19 ?_
  decide +kernel

theorem step286988 : Forces 13 101 13 [1,3,0,5,7,11,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step367287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367288⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367289⟩, True.intro⟩, True.intro⟩, step367290⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197596 : Forces 13 101 12 [1,3,0,5,7,11,0,10,9,0,6,2] [] Required := by
  refine advance 3 5 ?_ step286988
  decide +kernel

theorem step367291 : Forces 13 101 14 [1,3,0,5,7,0,11,10,9,0,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step367292 : Forces 13 101 14 [1,3,13,5,7,0,11,10,9,0,6,2] [] Required := by
  refine collision 1 4 6 8 21 ?_
  decide +kernel

theorem step413300 : Forces 13 101 15 [1,3,0,5,7,13,11,10,9,0,6,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step413301 : Forces 13 101 15 [1,3,14,5,7,13,11,10,9,0,6,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step413302 : Forces 13 101 15 [1,3,0,5,7,13,11,10,9,14,6,2] [] Required := by
  refine collision 4 6 9 11 20 ?_
  decide +kernel

theorem step367293 : Forces 13 101 14 [1,3,0,5,7,13,11,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step413300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413301⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413302⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367294 : Forces 13 101 14 [1,3,0,5,7,0,11,10,9,13,6,2] [] Required := by
  refine collision 6 8 9 12 21 ?_
  decide +kernel

theorem step286989 : Forces 13 101 13 [1,3,0,5,7,0,11,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step367291 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367292⟩, True.intro⟩, True.intro⟩, step367293⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367294⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197597 : Forces 13 101 12 [1,3,0,5,7,0,11,10,9,0,6,2] [] Required := by
  refine advance 3 5 ?_ step286989
  decide +kernel

theorem step197598 : Forces 13 101 12 [1,3,0,5,7,0,0,10,9,11,6,2] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step123882 : Forces 13 101 11 [1,3,0,5,7,0,0,10,9,0,6,2] [] Required := by
  refine splitGap ?_ step197594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197595⟩, True.intro⟩, True.intro⟩, step197596⟩, step197597⟩, True.intro⟩, True.intro⟩, step197598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197599 : Forces 13 101 12 [1,3,0,5,7,0,0,0,9,10,6,2] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step197600 : Forces 13 101 12 [1,3,11,5,7,0,0,0,9,10,6,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step197601 : Forces 13 101 12 [1,3,0,5,7,11,0,0,9,10,6,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step367295 : Forces 13 101 14 [1,3,0,5,7,0,11,0,9,10,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step367296 : Forces 13 101 14 [1,3,13,5,7,0,11,0,9,10,6,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step367297 : Forces 13 101 14 [1,3,0,5,7,13,11,0,9,10,6,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step413303 : Forces 13 101 15 [1,3,0,5,7,0,11,13,9,10,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413304 : Forces 13 101 15 [1,3,14,5,7,0,11,13,9,10,6,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step413305 : Forces 13 101 15 [1,3,0,5,7,14,11,13,9,10,6,2] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step367298 : Forces 13 101 14 [1,3,0,5,7,0,11,13,9,10,6,2] [] Required := by
  refine splitGap ?_ step413303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413304⟩, True.intro⟩, True.intro⟩, step413305⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286990 : Forces 13 101 13 [1,3,0,5,7,0,11,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step367295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367296⟩, True.intro⟩, True.intro⟩, step367297⟩, True.intro⟩, step367298⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197602 : Forces 13 101 12 [1,3,0,5,7,0,11,0,9,10,6,2] [] Required := by
  refine advance 3 5 ?_ step286990
  decide +kernel

theorem step197603 : Forces 13 101 12 [1,3,0,5,7,0,0,11,9,10,6,2] [] Required := by
  refine priced 9 [(1,p 0x1344731439882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step123883 : Forces 13 101 11 [1,3,0,5,7,0,0,0,9,10,6,2] [] Required := by
  refine splitGap ?_ step197599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197600⟩, True.intro⟩, True.intro⟩, step197601⟩, step197602⟩, step197603⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67748 : Forces 13 101 10 [1,3,0,5,7,0,0,0,9,0,6,2] [] Required := by
  refine splitGap ?_ step123878 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123879⟩, True.intro⟩, True.intro⟩, step123880⟩, step123881⟩, step123882⟩, True.intro⟩, step123883⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step123884 : Forces 13 101 11 [1,3,0,5,7,0,0,0,0,9,6,2] [10] Required := by
  refine priced 18 [(1,p 0x196534c831439882c518828c2),(1,p 0x194d3447314318824418820c2),(1,p 0x9a689e318a1c318818c2)] ?_
  decide +kernel

theorem step123885 : Forces 13 101 11 [1,3,10,5,7,0,0,0,0,9,6,2] [] Required := by
  refine collision 2 4 9 11 15 ?_
  decide +kernel

theorem step123886 : Forces 13 101 11 [1,3,0,5,7,10,0,0,0,9,6,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step197604 : Forces 13 101 12 [1,3,0,5,7,0,10,0,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step197605 : Forces 13 101 12 [1,3,11,5,7,0,10,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step367299 : Forces 13 101 14 [1,3,0,5,7,11,10,0,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step367300 : Forces 13 101 14 [1,3,13,5,7,11,10,0,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step367301 : Forces 13 101 14 [1,3,0,5,7,11,10,13,0,9,6,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step367302 : Forces 13 101 14 [1,3,0,5,7,11,10,0,13,9,6,2] [] Required := by
  refine collision 4 7 8 11 28 ?_
  decide +kernel

theorem step286991 : Forces 13 101 13 [1,3,0,5,7,11,10,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step367299 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367300⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367301⟩, step367302⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197606 : Forces 13 101 12 [1,3,0,5,7,11,10,0,0,9,6,2] [] Required := by
  refine advance 3 5 ?_ step286991
  decide +kernel

theorem step367303 : Forces 13 101 14 [1,3,0,5,7,0,10,11,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step367304 : Forces 13 101 14 [1,3,13,5,7,0,10,11,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step413306 : Forces 13 101 15 [1,3,0,5,7,13,10,11,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413307 : Forces 13 101 15 [1,3,14,5,7,13,10,11,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413308 : Forces 13 101 15 [1,3,0,5,7,13,10,11,14,9,6,2] [] Required := by
  refine collision 5 7 8 10 23 ?_
  decide +kernel

theorem step367305 : Forces 13 101 14 [1,3,0,5,7,13,10,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step413306 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413307⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413308⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413309 : Forces 13 101 15 [1,3,0,5,7,0,10,11,13,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413310 : Forces 13 101 15 [1,3,14,5,7,0,10,11,13,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413311 : Forces 13 101 15 [1,3,0,5,7,14,10,11,13,9,6,2] [] Required := by
  refine collision 5 7 7 9 24 ?_
  decide +kernel

theorem step367306 : Forces 13 101 14 [1,3,0,5,7,0,10,11,13,9,6,2] [] Required := by
  refine splitGap ?_ step413309 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413310⟩, True.intro⟩, True.intro⟩, step413311⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286992 : Forces 13 101 13 [1,3,0,5,7,0,10,11,0,9,6,2] [] Required := by
  refine splitGap ?_ step367303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367304⟩, True.intro⟩, True.intro⟩, step367305⟩, True.intro⟩, True.intro⟩, step367306⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197607 : Forces 13 101 12 [1,3,0,5,7,0,10,11,0,9,6,2] [] Required := by
  refine advance 3 5 ?_ step286992
  decide +kernel

theorem step367307 : Forces 13 101 14 [1,3,0,5,7,0,10,0,11,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step367308 : Forces 13 101 14 [1,3,13,5,7,0,10,0,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step367309 : Forces 13 101 14 [1,3,0,5,7,13,10,0,11,9,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step413312 : Forces 13 101 15 [1,3,0,5,7,0,10,13,11,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413313 : Forces 13 101 15 [1,3,14,5,7,0,10,13,11,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413314 : Forces 13 101 15 [1,3,0,5,7,14,10,13,11,9,6,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step367310 : Forces 13 101 14 [1,3,0,5,7,0,10,13,11,9,6,2] [] Required := by
  refine splitGap ?_ step413312 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413313⟩, True.intro⟩, True.intro⟩, step413314⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286993 : Forces 13 101 13 [1,3,0,5,7,0,10,0,11,9,6,2] [] Required := by
  refine splitGap ?_ step367307 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367308⟩, True.intro⟩, True.intro⟩, step367309⟩, True.intro⟩, step367310⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197608 : Forces 13 101 12 [1,3,0,5,7,0,10,0,11,9,6,2] [] Required := by
  refine advance 3 5 ?_ step286993
  decide +kernel

theorem step123887 : Forces 13 101 11 [1,3,0,5,7,0,10,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step197604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197605⟩, True.intro⟩, True.intro⟩, step197606⟩, True.intro⟩, step197607⟩, step197608⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197609 : Forces 13 101 12 [1,3,0,5,7,0,0,10,0,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step197610 : Forces 13 101 12 [1,3,11,5,7,0,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step367311 : Forces 13 101 14 [1,3,0,5,7,11,0,10,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step367312 : Forces 13 101 14 [1,3,13,5,7,11,0,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step367313 : Forces 13 101 14 [1,3,0,5,7,11,13,10,0,9,6,2] [] Required := by
  refine collision 3 6 6 8 23 ?_
  decide +kernel

theorem step367314 : Forces 13 101 14 [1,3,0,5,7,11,0,10,13,9,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step286994 : Forces 13 101 13 [1,3,0,5,7,11,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step367311 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367312⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367313⟩, True.intro⟩, step367314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197611 : Forces 13 101 12 [1,3,0,5,7,11,0,10,0,9,6,2] [] Required := by
  refine advance 3 5 ?_ step286994
  decide +kernel

theorem step367315 : Forces 13 101 14 [1,3,0,5,7,0,11,10,0,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step367316 : Forces 13 101 14 [1,3,13,5,7,0,11,10,0,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step413315 : Forces 13 101 15 [1,3,0,5,7,13,11,10,0,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step413316 : Forces 13 101 15 [1,3,14,5,7,13,11,10,0,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413317 : Forces 13 101 15 [1,3,0,5,7,13,11,10,14,9,6,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step367317 : Forces 13 101 14 [1,3,0,5,7,13,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step413315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413316⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413317⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step413318 : Forces 13 101 15 [1,3,0,5,7,0,11,10,13,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413319 : Forces 13 101 15 [1,3,14,5,7,0,11,10,13,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413320 : Forces 13 101 15 [1,3,0,5,7,14,11,10,13,9,6,2] [] Required := by
  refine collision 4 7 7 10 32 ?_
  decide +kernel

theorem step367318 : Forces 13 101 14 [1,3,0,5,7,0,11,10,13,9,6,2] [] Required := by
  refine splitGap ?_ step413318 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413319⟩, True.intro⟩, True.intro⟩, step413320⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286995 : Forces 13 101 13 [1,3,0,5,7,0,11,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step367315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367316⟩, True.intro⟩, True.intro⟩, step367317⟩, True.intro⟩, True.intro⟩, step367318⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197612 : Forces 13 101 12 [1,3,0,5,7,0,11,10,0,9,6,2] [] Required := by
  refine advance 3 5 ?_ step286995
  decide +kernel

theorem step367319 : Forces 13 101 14 [1,3,0,5,7,0,0,10,11,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step367320 : Forces 13 101 14 [1,3,13,5,7,0,0,10,11,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step367321 : Forces 13 101 14 [1,3,0,5,7,13,0,10,11,9,6,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step413321 : Forces 13 101 15 [1,3,0,5,7,0,13,10,11,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413322 : Forces 13 101 15 [1,3,14,5,7,0,13,10,11,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413323 : Forces 13 101 15 [1,3,0,5,7,14,13,10,11,9,6,2] [] Required := by
  refine collision 3 6 8 11 26 ?_
  decide +kernel

theorem step367322 : Forces 13 101 14 [1,3,0,5,7,0,13,10,11,9,6,2] [] Required := by
  refine splitGap ?_ step413321 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413322⟩, True.intro⟩, True.intro⟩, step413323⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286996 : Forces 13 101 13 [1,3,0,5,7,0,0,10,11,9,6,2] [] Required := by
  refine splitGap ?_ step367319 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367320⟩, True.intro⟩, True.intro⟩, step367321⟩, step367322⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197613 : Forces 13 101 12 [1,3,0,5,7,0,0,10,11,9,6,2] [] Required := by
  refine advance 3 5 ?_ step286996
  decide +kernel

theorem step123888 : Forces 13 101 11 [1,3,0,5,7,0,0,10,0,9,6,2] [] Required := by
  refine splitGap ?_ step197609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197610⟩, True.intro⟩, True.intro⟩, step197611⟩, step197612⟩, True.intro⟩, step197613⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197614 : Forces 13 101 12 [1,3,0,5,7,0,0,0,10,9,6,2] [11] Required := by
  refine priced 18 [(1,p 0x6534c831439882c518828c2),(1,p 0x4d3447314318824418820c2),(1,p 0x2689e318a1c318818c2)] ?_
  decide +kernel

theorem step197615 : Forces 13 101 12 [1,3,11,5,7,0,0,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step367323 : Forces 13 101 14 [1,3,0,5,7,11,0,0,10,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x32992730839439c82c518828c2),(1,p 0x134c839839ca24418820c2),(1,p 0x9a239cc1c318818c2)] ?_
  decide +kernel

theorem step367324 : Forces 13 101 14 [1,3,13,5,7,11,0,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step413324 : Forces 13 101 15 [1,3,0,5,7,11,13,0,10,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step413325 : Forces 13 101 15 [1,3,14,5,7,11,13,0,10,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413326 : Forces 13 101 15 [1,3,0,5,7,11,13,14,10,9,6,2] [] Required := by
  refine collision 6 8 8 12 27 ?_
  decide +kernel

theorem step367325 : Forces 13 101 14 [1,3,0,5,7,11,13,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step413324 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step413326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step367326 : Forces 13 101 14 [1,3,0,5,7,11,0,13,10,9,6,2] [] Required := by
  refine collision 3 6 7 9 23 ?_
  decide +kernel

theorem step286997 : Forces 13 101 13 [1,3,0,5,7,11,0,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step367323 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367324⟩, True.intro⟩, True.intro⟩, True.intro⟩, step367325⟩, step367326⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197616 : Forces 13 101 12 [1,3,0,5,7,11,0,0,10,9,6,2] [] Required := by
  refine advance 3 5 ?_ step286997
  decide +kernel

theorem step367327 : Forces 13 101 14 [1,3,0,5,7,0,11,0,10,9,6,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step367328 : Forces 13 101 14 [1,3,13,5,7,0,11,0,10,9,6,2] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step367329 : Forces 13 101 14 [1,3,0,5,7,13,11,0,10,9,6,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step413327 : Forces 13 101 15 [1,3,0,5,7,0,11,13,10,9,6,2] [14] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step413328 : Forces 13 101 15 [1,3,14,5,7,0,11,13,10,9,6,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step413329 : Forces 13 101 15 [1,3,0,5,7,14,11,13,10,9,6,2] [] Required := by
  refine collision 5 7 8 11 25 ?_
  decide +kernel

theorem step367330 : Forces 13 101 14 [1,3,0,5,7,0,11,13,10,9,6,2] [] Required := by
  refine splitGap ?_ step413327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step413328⟩, True.intro⟩, True.intro⟩, step413329⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step286998 : Forces 13 101 13 [1,3,0,5,7,0,11,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step367327 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step367328⟩, True.intro⟩, True.intro⟩, step367329⟩, True.intro⟩, step367330⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step197617 : Forces 13 101 12 [1,3,0,5,7,0,11,0,10,9,6,2] [] Required := by
  refine advance 3 5 ?_ step286998
  decide +kernel

theorem step197618 : Forces 13 101 12 [1,3,0,5,7,0,0,11,10,9,6,2] [] Required := by
  refine priced 9 [(1,p 0x1344731439882c518828c2),(2,p 0x1e318c)] ?_
  decide +kernel

theorem step123889 : Forces 13 101 11 [1,3,0,5,7,0,0,0,10,9,6,2] [] Required := by
  refine splitGap ?_ step197614 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step197615⟩, True.intro⟩, True.intro⟩, step197616⟩, step197617⟩, step197618⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step67749 : Forces 13 101 10 [1,3,0,5,7,0,0,0,0,9,6,2] [] Required := by
  refine splitGap ?_ step123884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step123885⟩, True.intro⟩, True.intro⟩, step123886⟩, step123887⟩, step123888⟩, step123889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
