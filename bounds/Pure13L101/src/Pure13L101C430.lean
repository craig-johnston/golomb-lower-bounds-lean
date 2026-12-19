import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step28073 : Forces 13 101 9 [1,4,0,7,0,0,0,2,0,0,6,3] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step28074 : Forces 13 101 9 [1,4,8,7,0,0,0,2,0,0,6,3] [] Required := by
  refine priced 3 [(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step112765 : Forces 13 101 11 [1,4,0,7,8,0,0,2,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step112766 : Forces 13 101 11 [1,4,10,7,8,0,0,2,0,0,6,3] [] Required := by
  refine collision 0 3 3 5 15 ?_
  decide +kernel

theorem step180300 : Forces 13 101 12 [1,4,0,7,8,10,0,2,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step180301 : Forces 13 101 12 [1,4,11,7,8,10,0,2,0,0,6,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step180302 : Forces 13 101 12 [1,4,0,7,8,10,11,2,0,0,6,3] [] Required := by
  refine priced 10000 [(455,p 0x32c98940a49c4a4c34618830c2),(454,p 0x32c98940a49c4a4c34518828c2)] ?_
  decide +kernel

theorem step180303 : Forces 13 101 12 [1,4,0,7,8,10,0,2,11,0,6,3] [] Required := by
  refine priced 28 [(1,p 0xc98a48c520a92730939441c834518828c2),(2,p 0x64c52462904c939841ca2c518828c2)] ?_
  decide +kernel

theorem step268251 : Forces 13 101 13 [1,4,0,7,8,10,0,2,0,11,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268252 : Forces 13 101 13 [1,4,12,7,8,10,0,2,0,11,6,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step357764 : Forces 13 101 14 [1,4,0,7,8,10,12,2,0,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step357765 : Forces 13 101 14 [1,4,13,7,8,10,12,2,0,11,6,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step357766 : Forces 13 101 14 [1,4,0,7,8,10,12,2,13,11,6,3] [] Required := by
  refine collision 4 7 8 11 30 ?_
  decide +kernel

theorem step268253 : Forces 13 101 13 [1,4,0,7,8,10,12,2,0,11,6,3] [] Required := by
  refine splitGap ?_ step357764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357765⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357766⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268254 : Forces 13 101 13 [1,4,0,7,8,10,0,2,12,11,6,3] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step180304 : Forces 13 101 12 [1,4,0,7,8,10,0,2,0,11,6,3] [] Required := by
  refine splitGap ?_ step268251 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268252⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268253⟩, True.intro⟩, step268254⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112767 : Forces 13 101 11 [1,4,0,7,8,10,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step180300 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180301⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180302⟩, True.intro⟩, step180303⟩, step180304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180305 : Forces 13 101 12 [1,4,0,7,8,0,10,2,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step180306 : Forces 13 101 12 [1,4,11,7,8,0,10,2,0,0,6,3] [] Required := by
  refine collision 1 3 3 5 15 ?_
  decide +kernel

theorem step180307 : Forces 13 101 12 [1,4,0,7,8,11,10,2,0,0,6,3] [] Required := by
  refine priced 10000 [(455,p 0x32c98940a49c4a4c34618830c2),(454,p 0x32c98940a49c4a4c34518828c2),(909,p 0x5294)] ?_
  decide +kernel

theorem step180308 : Forces 13 101 12 [1,4,0,7,8,0,10,2,11,0,6,3] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step357767 : Forces 13 101 14 [1,4,0,7,8,0,10,2,0,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357768 : Forces 13 101 14 [1,4,13,7,8,0,10,2,0,11,6,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step408260 : Forces 13 101 15 [1,4,0,7,8,13,10,2,0,11,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408261 : Forces 13 101 15 [1,4,14,7,8,13,10,2,0,11,6,3] [] Required := by
  refine collision 1 4 5 8 25 ?_
  decide +kernel

theorem step408262 : Forces 13 101 15 [1,4,0,7,8,13,10,2,14,11,6,3] [] Required := by
  refine collision 4 7 8 11 31 ?_
  decide +kernel

theorem step357769 : Forces 13 101 14 [1,4,0,7,8,13,10,2,0,11,6,3] [] Required := by
  refine splitGap ?_ step408260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408262⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357770 : Forces 13 101 14 [1,4,0,7,8,0,10,2,13,11,6,3] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step268255 : Forces 13 101 13 [1,4,0,7,8,0,10,2,0,11,6,3] [] Required := by
  refine splitGap ?_ step357767 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357768⟩, True.intro⟩, True.intro⟩, step357769⟩, True.intro⟩, True.intro⟩, step357770⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180309 : Forces 13 101 12 [1,4,0,7,8,0,10,2,0,11,6,3] [] Required := by
  refine advance 6 8 ?_ step268255
  decide +kernel

theorem step112768 : Forces 13 101 11 [1,4,0,7,8,0,10,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step180305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180306⟩, True.intro⟩, True.intro⟩, step180307⟩, True.intro⟩, True.intro⟩, step180308⟩, step180309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112769 : Forces 13 101 11 [1,4,0,7,8,0,0,2,10,0,6,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step180310 : Forces 13 101 12 [1,4,0,7,8,0,0,2,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step180311 : Forces 13 101 12 [1,4,11,7,8,0,0,2,0,10,6,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step180312 : Forces 13 101 12 [1,4,0,7,8,11,0,2,0,10,6,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step268256 : Forces 13 101 13 [1,4,0,7,8,0,11,2,0,10,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step268257 : Forces 13 101 13 [1,4,12,7,8,0,11,2,0,10,6,3] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step408263 : Forces 13 101 15 [1,4,0,7,8,12,11,2,0,10,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408264 : Forces 13 101 15 [1,4,14,7,8,12,11,2,0,10,6,3] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step408265 : Forces 13 101 15 [1,4,0,7,8,12,11,2,14,10,6,3] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step357771 : Forces 13 101 14 [1,4,0,7,8,12,11,2,0,10,6,3] [] Required := by
  refine splitGap ?_ step408263 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408264⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408265⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268258 : Forces 13 101 13 [1,4,0,7,8,12,11,2,0,10,6,3] [] Required := by
  refine advance 6 8 ?_ step357771
  decide +kernel

theorem step268259 : Forces 13 101 13 [1,4,0,7,8,0,11,2,12,10,6,3] [] Required := by
  refine priced 11 [(1,p 0x4c831441882c518828c2),(1,p 0x631818c6)] ?_
  decide +kernel

theorem step180313 : Forces 13 101 12 [1,4,0,7,8,0,11,2,0,10,6,3] [] Required := by
  refine splitGap ?_ step268256 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268257⟩, True.intro⟩, True.intro⟩, step268258⟩, True.intro⟩, True.intro⟩, step268259⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180314 : Forces 13 101 12 [1,4,0,7,8,0,0,2,11,10,6,3] [] Required := by
  refine priced 9999 [(667,p 0x134c831439882c518828c2),(666,p 0x13447314318824418820c2)] ?_
  decide +kernel

theorem step112770 : Forces 13 101 11 [1,4,0,7,8,0,0,2,0,10,6,3] [] Required := by
  refine splitGap ?_ step180310 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180311⟩, True.intro⟩, True.intro⟩, step180312⟩, step180313⟩, True.intro⟩, step180314⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60240 : Forces 13 101 10 [1,4,0,7,8,0,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step112765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112766⟩, True.intro⟩, True.intro⟩, step112767⟩, step112768⟩, True.intro⟩, step112769⟩, step112770⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28075 : Forces 13 101 9 [1,4,0,7,8,0,0,2,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step60240
  decide +kernel

theorem step112771 : Forces 13 101 11 [1,4,0,7,0,8,0,2,0,0,6,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112772 : Forces 13 101 11 [1,4,10,7,0,8,0,2,0,0,6,3] [] Required := by
  refine priced 5 [(1,p 0x65529282641cc3462902946)] ?_
  decide +kernel

theorem step180315 : Forces 13 101 12 [1,4,0,7,10,8,0,2,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step180316 : Forces 13 101 12 [1,4,11,7,10,8,0,2,0,0,6,3] [] Required := by
  refine collision 2 4 4 6 18 ?_
  decide +kernel

theorem step268260 : Forces 13 101 13 [1,4,0,7,10,8,11,2,0,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step268261 : Forces 13 101 13 [1,4,12,7,10,8,11,2,0,0,6,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step268262 : Forces 13 101 13 [1,4,0,7,10,8,11,2,12,0,6,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step268263 : Forces 13 101 13 [1,4,0,7,10,8,11,2,0,12,6,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step180317 : Forces 13 101 12 [1,4,0,7,10,8,11,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step268260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268261⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268262⟩, step268263⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268264 : Forces 13 101 13 [1,4,0,7,10,8,0,2,11,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step268265 : Forces 13 101 13 [1,4,12,7,10,8,0,2,11,0,6,3] [] Required := by
  refine collision 0 3 3 5 17 ?_
  decide +kernel

theorem step268266 : Forces 13 101 13 [1,4,0,7,10,8,12,2,11,0,6,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step268267 : Forces 13 101 13 [1,4,0,7,10,8,0,2,11,12,6,3] [] Required := by
  refine collision 4 6 9 11 18 ?_
  decide +kernel

theorem step180318 : Forces 13 101 12 [1,4,0,7,10,8,0,2,11,0,6,3] [] Required := by
  refine splitGap ?_ step268264 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268265⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268266⟩, True.intro⟩, True.intro⟩, step268267⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180319 : Forces 13 101 12 [1,4,0,7,10,8,0,2,0,11,6,3] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step112773 : Forces 13 101 11 [1,4,0,7,10,8,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step180315 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180316⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180317⟩, True.intro⟩, step180318⟩, step180319⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180320 : Forces 13 101 12 [1,4,0,7,0,8,10,2,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step180321 : Forces 13 101 12 [1,4,11,7,0,8,10,2,0,0,6,3] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step180322 : Forces 13 101 12 [1,4,0,7,11,8,10,2,0,0,6,3] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step408266 : Forces 13 101 15 [1,4,0,7,0,8,10,2,11,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step408267 : Forces 13 101 15 [1,4,14,7,0,8,10,2,11,0,6,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step408268 : Forces 13 101 15 [1,4,0,7,14,8,10,2,11,0,6,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e34518828c2)] ?_
  decide +kernel

theorem step408269 : Forces 13 101 15 [1,4,0,7,0,8,10,2,11,14,6,3] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step357772 : Forces 13 101 14 [1,4,0,7,0,8,10,2,11,0,6,3] [] Required := by
  refine splitGap ?_ step408266 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408267⟩, True.intro⟩, step408268⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268268 : Forces 13 101 13 [1,4,0,7,0,8,10,2,11,0,6,3] [] Required := by
  refine advance 7 9 ?_ step357772
  decide +kernel

theorem step180323 : Forces 13 101 12 [1,4,0,7,0,8,10,2,11,0,6,3] [] Required := by
  refine advance 6 8 ?_ step268268
  decide +kernel

theorem step180324 : Forces 13 101 12 [1,4,0,7,0,8,10,2,0,11,6,3] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step112774 : Forces 13 101 11 [1,4,0,7,0,8,10,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step180320 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180321⟩, True.intro⟩, step180322⟩, True.intro⟩, True.intro⟩, True.intro⟩, step180323⟩, step180324⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180325 : Forces 13 101 12 [1,4,0,7,0,8,0,2,10,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step357773 : Forces 13 101 14 [1,4,11,7,0,8,0,2,10,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step357774 : Forces 13 101 14 [1,4,11,7,13,8,0,2,10,0,6,3] [] Required := by
  refine priced 10000 [(556,p 0xc98a48c520992730939439c8),(555,p 0x64c52462904c939841ca)] ?_
  decide +kernel

theorem step357775 : Forces 13 101 14 [1,4,11,7,0,8,13,2,10,0,6,3] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step357776 : Forces 13 101 14 [1,4,11,7,0,8,0,2,10,13,6,3] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step268269 : Forces 13 101 13 [1,4,11,7,0,8,0,2,10,0,6,3] [] Required := by
  refine splitGap ?_ step357773 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357774⟩, True.intro⟩, step357775⟩, True.intro⟩, True.intro⟩, step357776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180326 : Forces 13 101 12 [1,4,11,7,0,8,0,2,10,0,6,3] [] Required := by
  refine advance 7 9 ?_ step268269
  decide +kernel

theorem step357777 : Forces 13 101 14 [1,4,0,7,11,8,0,2,10,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step357778 : Forces 13 101 14 [1,4,13,7,11,8,0,2,10,0,6,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step357779 : Forces 13 101 14 [1,4,0,7,11,8,13,2,10,0,6,3] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e34518828c2)] ?_
  decide +kernel

theorem step357780 : Forces 13 101 14 [1,4,0,7,11,8,0,2,10,13,6,3] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step268270 : Forces 13 101 13 [1,4,0,7,11,8,0,2,10,0,6,3] [] Required := by
  refine splitGap ?_ step357777 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357778⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357779⟩, True.intro⟩, True.intro⟩, step357780⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180327 : Forces 13 101 12 [1,4,0,7,11,8,0,2,10,0,6,3] [] Required := by
  refine advance 7 9 ?_ step268270
  decide +kernel

theorem step408270 : Forces 13 101 15 [1,4,0,7,0,8,11,2,10,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step408271 : Forces 13 101 15 [1,4,14,7,0,8,11,2,10,0,6,3] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step408272 : Forces 13 101 15 [1,4,0,7,14,8,11,2,10,0,6,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step408273 : Forces 13 101 15 [1,4,0,7,0,8,11,2,10,14,6,3] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step357781 : Forces 13 101 14 [1,4,0,7,0,8,11,2,10,0,6,3] [] Required := by
  refine splitGap ?_ step408270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408271⟩, True.intro⟩, step408272⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408273⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268271 : Forces 13 101 13 [1,4,0,7,0,8,11,2,10,0,6,3] [] Required := by
  refine advance 6 8 ?_ step357781
  decide +kernel

theorem step180328 : Forces 13 101 12 [1,4,0,7,0,8,11,2,10,0,6,3] [] Required := by
  refine advance 7 9 ?_ step268271
  decide +kernel

theorem step180329 : Forces 13 101 12 [1,4,0,7,0,8,0,2,10,11,6,3] [] Required := by
  refine priced 7 [(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step112775 : Forces 13 101 11 [1,4,0,7,0,8,0,2,10,0,6,3] [] Required := by
  refine splitGap ?_ step180325 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180326⟩, True.intro⟩, step180327⟩, True.intro⟩, step180328⟩, True.intro⟩, True.intro⟩, step180329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180330 : Forces 13 101 12 [1,4,0,7,0,8,0,2,0,10,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180331 : Forces 13 101 12 [1,4,11,7,0,8,0,2,0,10,6,3] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step180332 : Forces 13 101 12 [1,4,0,7,11,8,0,2,0,10,6,3] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step180333 : Forces 13 101 12 [1,4,0,7,0,8,11,2,0,10,6,3] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step180334 : Forces 13 101 12 [1,4,0,7,0,8,0,2,11,10,6,3] [] Required := by
  refine priced 7 [(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step112776 : Forces 13 101 11 [1,4,0,7,0,8,0,2,0,10,6,3] [] Required := by
  refine splitGap ?_ step180330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180331⟩, True.intro⟩, step180332⟩, True.intro⟩, step180333⟩, True.intro⟩, step180334⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60241 : Forces 13 101 10 [1,4,0,7,0,8,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step112771 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112772⟩, True.intro⟩, step112773⟩, True.intro⟩, step112774⟩, True.intro⟩, step112775⟩, step112776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28076 : Forces 13 101 9 [1,4,0,7,0,8,0,2,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step60241
  decide +kernel

theorem step180335 : Forces 13 101 12 [1,4,0,7,0,0,8,2,0,0,6,3] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step180336 : Forces 13 101 12 [1,4,11,7,0,0,8,2,0,0,6,3] [] Required := by
  refine priced 10002 [(345,p 0x1964c4a05a4e4d118a40a51852882942),(1724,p 0x32992940949c89a2948),(345,p 0x194c94a06962948)] ?_
  decide +kernel

theorem step268272 : Forces 13 101 13 [1,4,0,7,11,0,8,2,0,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357782 : Forces 13 101 14 [1,4,12,7,11,0,8,2,0,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step357783 : Forces 13 101 14 [1,4,12,7,11,13,8,2,0,0,6,3] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step357784 : Forces 13 101 14 [1,4,12,7,11,0,8,2,13,0,6,3] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step357785 : Forces 13 101 14 [1,4,12,7,11,0,8,2,0,13,6,3] [] Required := by
  refine collision 2 4 9 11 19 ?_
  decide +kernel

theorem step268273 : Forces 13 101 13 [1,4,12,7,11,0,8,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step357782 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357783⟩, True.intro⟩, True.intro⟩, step357784⟩, step357785⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357786 : Forces 13 101 14 [1,4,0,7,11,12,8,2,0,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step357787 : Forces 13 101 14 [1,4,13,7,11,12,8,2,0,0,6,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step357788 : Forces 13 101 14 [1,4,0,7,11,12,8,2,13,0,6,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step357789 : Forces 13 101 14 [1,4,0,7,11,12,8,2,0,13,6,3] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step268274 : Forces 13 101 13 [1,4,0,7,11,12,8,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step357786 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357787⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357788⟩, step357789⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268275 : Forces 13 101 13 [1,4,0,7,11,0,8,2,12,0,6,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c831441882c518828c2)] ?_
  decide +kernel

theorem step268276 : Forces 13 101 13 [1,4,0,7,11,0,8,2,0,12,6,3] [] Required := by
  refine collision 3 5 9 11 18 ?_
  decide +kernel

theorem step180337 : Forces 13 101 12 [1,4,0,7,11,0,8,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step268272 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268273⟩, True.intro⟩, True.intro⟩, step268274⟩, True.intro⟩, True.intro⟩, step268275⟩, step268276⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268277 : Forces 13 101 13 [1,4,0,7,0,11,8,2,0,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step268278 : Forces 13 101 13 [1,4,12,7,0,11,8,2,0,0,6,3] [] Required := by
  refine collision 2 4 5 7 19 ?_
  decide +kernel

theorem step268279 : Forces 13 101 13 [1,4,0,7,12,11,8,2,0,0,6,3] [] Required := by
  refine collision 3 5 5 7 19 ?_
  decide +kernel

theorem step357790 : Forces 13 101 14 [1,4,0,7,0,11,8,2,12,0,6,3] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step357791 : Forces 13 101 14 [1,4,13,7,0,11,8,2,12,0,6,3] [] Required := by
  refine priced 3 [(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step357792 : Forces 13 101 14 [1,4,0,7,13,11,8,2,12,0,6,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e2c518828c2),(1,p 0x18c6)] ?_
  decide +kernel

theorem step357793 : Forces 13 101 14 [1,4,0,7,0,11,8,2,12,13,6,3] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step268280 : Forces 13 101 13 [1,4,0,7,0,11,8,2,12,0,6,3] [] Required := by
  refine splitGap ?_ step357790 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357791⟩, True.intro⟩, step357792⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357793⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268281 : Forces 13 101 13 [1,4,0,7,0,11,8,2,0,12,6,3] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step180338 : Forces 13 101 12 [1,4,0,7,0,11,8,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step268277 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268278⟩, True.intro⟩, step268279⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268280⟩, step268281⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268282 : Forces 13 101 13 [1,4,0,7,0,0,8,2,11,0,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step268283 : Forces 13 101 13 [1,4,12,7,0,0,8,2,11,0,6,3] [] Required := by
  refine priced 1 [(1,p 0x294a1a294a)] ?_
  decide +kernel

theorem step268284 : Forces 13 101 13 [1,4,0,7,12,0,8,2,11,0,6,3] [] Required := by
  refine priced 10 [(1,p 0xc98a48c520528e4c831441882c518828c2)] ?_
  decide +kernel

theorem step408274 : Forces 13 101 15 [1,4,0,7,0,12,8,2,11,0,6,3] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step408275 : Forces 13 101 15 [1,4,14,7,0,12,8,2,11,0,6,3] [] Required := by
  refine collision 2 4 6 9 21 ?_
  decide +kernel

theorem step408276 : Forces 13 101 15 [1,4,0,7,14,12,8,2,11,0,6,3] [] Required := by
  refine collision 3 5 6 9 21 ?_
  decide +kernel

theorem step408277 : Forces 13 101 15 [1,4,0,7,0,12,8,2,11,14,6,3] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step357794 : Forces 13 101 14 [1,4,0,7,0,12,8,2,11,0,6,3] [] Required := by
  refine splitGap ?_ step408274 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408275⟩, True.intro⟩, step408276⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408277⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268285 : Forces 13 101 13 [1,4,0,7,0,12,8,2,11,0,6,3] [] Required := by
  refine advance 7 9 ?_ step357794
  decide +kernel

theorem step268286 : Forces 13 101 13 [1,4,0,7,0,0,8,2,11,12,6,3] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step180339 : Forces 13 101 12 [1,4,0,7,0,0,8,2,11,0,6,3] [] Required := by
  refine splitGap ?_ step268282 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268283⟩, True.intro⟩, step268284⟩, step268285⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268286⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268287 : Forces 13 101 13 [1,4,0,7,0,0,8,2,0,11,6,3] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step268288 : Forces 13 101 13 [1,4,12,7,0,0,8,2,0,11,6,3] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step357795 : Forces 13 101 14 [1,4,0,7,12,0,8,2,0,11,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357796 : Forces 13 101 14 [1,4,13,7,12,0,8,2,0,11,6,3] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step408278 : Forces 13 101 15 [1,4,0,7,12,13,8,2,0,11,6,3] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step408279 : Forces 13 101 15 [1,4,14,7,12,13,8,2,0,11,6,3] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step408280 : Forces 13 101 15 [1,4,0,7,12,13,8,2,14,11,6,3] [] Required := by
  refine collision 4 6 8 10 25 ?_
  decide +kernel

theorem step357797 : Forces 13 101 14 [1,4,0,7,12,13,8,2,0,11,6,3] [] Required := by
  refine splitGap ?_ step408278 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step408279⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step408280⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357798 : Forces 13 101 14 [1,4,0,7,12,0,8,2,13,11,6,3] [] Required := by
  refine priced 4999 [(345,p 0x4c8314418834518828c2),(172,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step268289 : Forces 13 101 13 [1,4,0,7,12,0,8,2,0,11,6,3] [] Required := by
  refine splitGap ?_ step357795 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357796⟩, True.intro⟩, True.intro⟩, step357797⟩, True.intro⟩, True.intro⟩, step357798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268290 : Forces 13 101 13 [1,4,0,7,0,12,8,2,0,11,6,3] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step268291 : Forces 13 101 13 [1,4,0,7,0,0,8,2,12,11,6,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step180340 : Forces 13 101 12 [1,4,0,7,0,0,8,2,0,11,6,3] [] Required := by
  refine splitGap ?_ step268287 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268288⟩, True.intro⟩, step268289⟩, step268290⟩, True.intro⟩, True.intro⟩, step268291⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112777 : Forces 13 101 11 [1,4,0,7,0,0,8,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step180335 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180336⟩, True.intro⟩, step180337⟩, step180338⟩, True.intro⟩, True.intro⟩, step180339⟩, step180340⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step60242 : Forces 13 101 10 [1,4,0,7,0,0,8,2,0,0,6,3] [] Required := by
  refine advance 6 8 ?_ step112777
  decide +kernel

theorem step28077 : Forces 13 101 9 [1,4,0,7,0,0,8,2,0,0,6,3] [] Required := by
  refine advance 10 12 ?_ step60242
  decide +kernel

theorem step28078 : Forces 13 101 9 [1,4,0,7,0,0,0,2,8,0,6,3] [] Required := by
  refine priced 10003 [(526,p 0x32629231482a9a231482c518828c2),(527,p 0x3262923148269a231482c518828c2),(526,p 0x1134529418c6),(1053,p 0x318c)] ?_
  decide +kernel

theorem step112778 : Forces 13 101 11 [1,4,0,7,0,0,0,2,0,8,6,3] [10] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step112779 : Forces 13 101 11 [1,4,10,7,0,0,0,2,0,8,6,3] [] Required := by
  refine collision 2 4 9 12 17 ?_
  decide +kernel

theorem step112780 : Forces 13 101 11 [1,4,0,7,10,0,0,2,0,8,6,3] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step180341 : Forces 13 101 12 [1,4,0,7,0,10,0,2,0,8,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step180342 : Forces 13 101 12 [1,4,11,7,0,10,0,2,0,8,6,3] [] Required := by
  refine priced 25 [(1,p 0x192d282641cc3462902946),(1,p 0xb94941120e61a3148),(4,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step268292 : Forces 13 101 13 [1,4,0,7,11,10,0,2,0,8,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step268293 : Forces 13 101 13 [1,4,12,7,11,10,0,2,0,8,6,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step268294 : Forces 13 101 13 [1,4,0,7,11,10,12,2,0,8,6,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step268295 : Forces 13 101 13 [1,4,0,7,11,10,0,2,12,8,6,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step180343 : Forces 13 101 12 [1,4,0,7,11,10,0,2,0,8,6,3] [] Required := by
  refine splitGap ?_ step268292 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268293⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268294⟩, True.intro⟩, step268295⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step268296 : Forces 13 101 13 [1,4,0,7,0,10,11,2,0,8,6,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step268297 : Forces 13 101 13 [1,4,12,7,0,10,11,2,0,8,6,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step433917 : Forces 13 101 16 [1,4,0,7,12,10,11,2,0,8,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433918 : Forces 13 101 16 [1,4,15,7,12,10,11,2,0,8,6,3] [] Required := by
  refine collision 2 4 4 6 22 ?_
  decide +kernel

theorem step433919 : Forces 13 101 16 [1,4,0,7,12,10,11,2,15,8,6,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step408281 : Forces 13 101 15 [1,4,0,7,12,10,11,2,0,8,6,3] [] Required := by
  refine splitGap ?_ step433917 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433918⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433919⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357799 : Forces 13 101 14 [1,4,0,7,12,10,11,2,0,8,6,3] [] Required := by
  refine advance 9 11 ?_ step408281
  decide +kernel

theorem step268298 : Forces 13 101 13 [1,4,0,7,12,10,11,2,0,8,6,3] [] Required := by
  refine advance 6 8 ?_ step357799
  decide +kernel

theorem step268299 : Forces 13 101 13 [1,4,0,7,0,10,11,2,12,8,6,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step180344 : Forces 13 101 12 [1,4,0,7,0,10,11,2,0,8,6,3] [] Required := by
  refine splitGap ?_ step268296 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step268297⟩, True.intro⟩, step268298⟩, True.intro⟩, True.intro⟩, True.intro⟩, step268299⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180345 : Forces 13 101 12 [1,4,0,7,0,10,0,2,11,8,6,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step112781 : Forces 13 101 11 [1,4,0,7,0,10,0,2,0,8,6,3] [] Required := by
  refine splitGap ?_ step180341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180342⟩, True.intro⟩, step180343⟩, True.intro⟩, step180344⟩, True.intro⟩, step180345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180346 : Forces 13 101 12 [1,4,0,7,0,0,10,2,0,8,6,3] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step180347 : Forces 13 101 12 [1,4,11,7,0,0,10,2,0,8,6,3] [] Required := by
  refine priced 4 [(1,p 0xa92940949c89a2948)] ?_
  decide +kernel

theorem step357800 : Forces 13 101 14 [1,4,0,7,11,0,10,2,0,8,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step357801 : Forces 13 101 14 [1,4,13,7,11,0,10,2,0,8,6,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step433920 : Forces 13 101 16 [1,4,0,7,11,13,10,2,0,8,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step445102 : Forces 13 101 17 [1,4,15,7,11,13,10,2,0,8,6,3] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c),(1,p 0x6494a04a4e),(1,p 0x264a50)] ?_
  decide +kernel

theorem step445103 : Forces 13 101 17 [1,4,15,7,11,13,10,2,16,8,6,3] [] Required := by
  refine collision 2 5 8 12 33 ?_
  decide +kernel

theorem step433921 : Forces 13 101 16 [1,4,15,7,11,13,10,2,0,8,6,3] [] Required := by
  refine splitGap ?_ step445102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445103⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step433922 : Forces 13 101 16 [1,4,0,7,11,13,10,2,15,8,6,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step408282 : Forces 13 101 15 [1,4,0,7,11,13,10,2,0,8,6,3] [] Required := by
  refine splitGap ?_ step433920 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433921⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433922⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357802 : Forces 13 101 14 [1,4,0,7,11,13,10,2,0,8,6,3] [] Required := by
  refine advance 9 11 ?_ step408282
  decide +kernel

theorem step357803 : Forces 13 101 14 [1,4,0,7,11,0,10,2,13,8,6,3] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step268300 : Forces 13 101 13 [1,4,0,7,11,0,10,2,0,8,6,3] [] Required := by
  refine splitGap ?_ step357800 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357801⟩, True.intro⟩, True.intro⟩, step357802⟩, True.intro⟩, True.intro⟩, step357803⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180348 : Forces 13 101 12 [1,4,0,7,11,0,10,2,0,8,6,3] [] Required := by
  refine advance 6 8 ?_ step268300
  decide +kernel

theorem step357804 : Forces 13 101 14 [1,4,0,7,0,11,10,2,0,8,6,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step357805 : Forces 13 101 14 [1,4,13,7,0,11,10,2,0,8,6,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step433923 : Forces 13 101 16 [1,4,0,7,13,11,10,2,0,8,6,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step433924 : Forces 13 101 16 [1,4,15,7,13,11,10,2,0,8,6,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step433925 : Forces 13 101 16 [1,4,0,7,13,11,10,2,15,8,6,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step408283 : Forces 13 101 15 [1,4,0,7,13,11,10,2,0,8,6,3] [] Required := by
  refine splitGap ?_ step433923 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step433924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step433925⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step357806 : Forces 13 101 14 [1,4,0,7,13,11,10,2,0,8,6,3] [] Required := by
  refine advance 9 11 ?_ step408283
  decide +kernel

theorem step357807 : Forces 13 101 14 [1,4,0,7,0,11,10,2,13,8,6,3] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step268301 : Forces 13 101 13 [1,4,0,7,0,11,10,2,0,8,6,3] [] Required := by
  refine splitGap ?_ step357804 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357805⟩, True.intro⟩, step357806⟩, True.intro⟩, True.intro⟩, True.intro⟩, step357807⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step180349 : Forces 13 101 12 [1,4,0,7,0,11,10,2,0,8,6,3] [] Required := by
  refine advance 6 8 ?_ step268301
  decide +kernel

theorem step180350 : Forces 13 101 12 [1,4,0,7,0,0,10,2,11,8,6,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step112782 : Forces 13 101 11 [1,4,0,7,0,0,10,2,0,8,6,3] [] Required := by
  refine splitGap ?_ step180346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step180347⟩, True.intro⟩, step180348⟩, step180349⟩, True.intro⟩, True.intro⟩, step180350⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step112783 : Forces 13 101 11 [1,4,0,7,0,0,0,2,10,8,6,3] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step60243 : Forces 13 101 10 [1,4,0,7,0,0,0,2,0,8,6,3] [] Required := by
  refine splitGap ?_ step112778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step112779⟩, True.intro⟩, step112780⟩, step112781⟩, step112782⟩, True.intro⟩, step112783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step28079 : Forces 13 101 9 [1,4,0,7,0,0,0,2,0,8,6,3] [] Required := by
  refine advance 10 12 ?_ step60243
  decide +kernel

theorem step12794 : Forces 13 101 8 [1,4,0,7,0,0,0,2,0,0,6,3] [] Required := by
  refine splitGap ?_ step28073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step28074⟩, True.intro⟩, step28075⟩, step28076⟩, step28077⟩, True.intro⟩, step28078⟩, step28079⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
