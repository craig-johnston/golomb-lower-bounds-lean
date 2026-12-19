import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step83081 : Forces 13 101 10 [1,0,0,0,7,0,5,3,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step221999 : Forces 13 101 12 [1,9,0,0,7,0,5,3,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step315181 : Forces 13 101 13 [1,9,11,0,7,0,5,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step385461 : Forces 13 101 14 [1,9,11,12,7,0,5,3,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step385462 : Forces 13 101 14 [1,9,11,12,7,13,5,3,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step385463 : Forces 13 101 14 [1,9,11,12,7,0,5,3,13,0,4,2] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step385464 : Forces 13 101 14 [1,9,11,12,7,0,5,3,0,13,4,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step315182 : Forces 13 101 13 [1,9,11,12,7,0,5,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step385461 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385462⟩, True.intro⟩, True.intro⟩, step385463⟩, step385464⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315183 : Forces 13 101 13 [1,9,11,0,7,12,5,3,0,0,4,2] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step315184 : Forces 13 101 13 [1,9,11,0,7,0,5,3,12,0,4,2] [] Required := by
  refine collision 1 3 6 9 20 ?_
  decide +kernel

theorem step385465 : Forces 13 101 14 [1,9,11,0,7,0,5,3,0,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step385466 : Forces 13 101 14 [1,9,11,13,7,0,5,3,0,12,4,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step385467 : Forces 13 101 14 [1,9,11,0,7,13,5,3,0,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step385468 : Forces 13 101 14 [1,9,11,0,7,0,5,3,13,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step315185 : Forces 13 101 13 [1,9,11,0,7,0,5,3,0,12,4,2] [] Required := by
  refine splitGap ?_ step385465 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385466⟩, True.intro⟩, step385467⟩, True.intro⟩, True.intro⟩, step385468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222000 : Forces 13 101 12 [1,9,11,0,7,0,5,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step315181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step315182⟩, True.intro⟩, step315183⟩, True.intro⟩, True.intro⟩, step315184⟩, step315185⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315186 : Forces 13 101 13 [1,9,0,11,7,0,5,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step385469 : Forces 13 101 14 [1,9,12,11,7,0,5,3,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step385470 : Forces 13 101 14 [1,9,12,11,7,13,5,3,0,0,4,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step385471 : Forces 13 101 14 [1,9,12,11,7,0,5,3,13,0,4,2] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step422853 : Forces 13 101 15 [1,9,12,11,7,0,5,3,0,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step422854 : Forces 13 101 15 [1,9,12,11,7,14,5,3,0,13,4,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step422855 : Forces 13 101 15 [1,9,12,11,7,0,5,3,14,13,4,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step385472 : Forces 13 101 14 [1,9,12,11,7,0,5,3,0,13,4,2] [] Required := by
  refine splitGap ?_ step422853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422854⟩, True.intro⟩, True.intro⟩, step422855⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315187 : Forces 13 101 13 [1,9,12,11,7,0,5,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step385469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385470⟩, True.intro⟩, True.intro⟩, step385471⟩, step385472⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315188 : Forces 13 101 13 [1,9,0,11,7,12,5,3,0,0,4,2] [] Required := by
  refine priced 9997 [(588,p 0x65931281893894984a4a3c518828c2),(588,p 0x194c94a04a4e24318818c2),(1177,p 0xa52818c6)] ?_
  decide +kernel

theorem step315189 : Forces 13 101 13 [1,9,0,11,7,0,5,3,12,0,4,2] [] Required := by
  refine priced 9997 [(294,p 0xc98a48c520628e4c9314418834518828c2),(294,p 0xc98a48c520628e4c931441882c518828c2),(294,p 0xc98a48c520528e4c931441882c518828c2),(1765,p 0x18c6)] ?_
  decide +kernel

theorem step315190 : Forces 13 101 13 [1,9,0,11,7,0,5,3,0,12,4,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step222001 : Forces 13 101 12 [1,9,0,11,7,0,5,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step315186 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315187⟩, True.intro⟩, True.intro⟩, step315188⟩, True.intro⟩, True.intro⟩, step315189⟩, step315190⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222002 : Forces 13 101 12 [1,9,0,0,7,11,5,3,0,0,4,2] [] Required := by
  refine priced 33 [(1,p 0x1964c4a0624e29261292912c518828c2),(6,p 0x653252812938b24318818c2)] ?_
  decide +kernel

theorem step222003 : Forces 13 101 12 [1,9,0,0,7,0,5,3,11,0,4,2] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51ca92629134518828c2),(416,p 0x19314918a40b51c99262912c518828c2)] ?_
  decide +kernel

theorem step315191 : Forces 13 101 13 [1,9,0,0,7,0,5,3,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step385473 : Forces 13 101 14 [1,9,12,0,7,0,5,3,0,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step422856 : Forces 13 101 15 [1,9,12,13,7,0,5,3,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step422857 : Forces 13 101 15 [1,9,12,13,7,14,5,3,0,11,4,2] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step422858 : Forces 13 101 15 [1,9,12,13,7,0,5,3,14,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step385474 : Forces 13 101 14 [1,9,12,13,7,0,5,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step422856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step422857⟩, True.intro⟩, True.intro⟩, step422858⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step385475 : Forces 13 101 14 [1,9,12,0,7,13,5,3,0,11,4,2] [] Required := by
  refine collision 1 3 5 8 21 ?_
  decide +kernel

theorem step385476 : Forces 13 101 14 [1,9,12,0,7,0,5,3,13,11,4,2] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step315192 : Forces 13 101 13 [1,9,12,0,7,0,5,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step385473 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385474⟩, True.intro⟩, step385475⟩, True.intro⟩, True.intro⟩, step385476⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step315193 : Forces 13 101 13 [1,9,0,12,7,0,5,3,0,11,4,2] [] Required := by
  refine priced 9997 [(714,p 0x64c4a0624e4c9314418834518828c2),(1429,p 0x631818c6)] ?_
  decide +kernel

theorem step315194 : Forces 13 101 13 [1,9,0,0,7,12,5,3,0,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step315195 : Forces 13 101 13 [1,9,0,0,7,0,5,3,12,11,4,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step222004 : Forces 13 101 12 [1,9,0,0,7,0,5,3,0,11,4,2] [] Required := by
  refine splitGap ?_ step315191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step315192⟩, step315193⟩, True.intro⟩, step315194⟩, True.intro⟩, True.intro⟩, step315195⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143952 : Forces 13 101 11 [1,9,0,0,7,0,5,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step221999 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step222000⟩, step222001⟩, True.intro⟩, step222002⟩, True.intro⟩, True.intro⟩, step222003⟩, step222004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83082 : Forces 13 101 10 [1,9,0,0,7,0,5,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step143952
  decide +kernel

theorem step143953 : Forces 13 101 11 [1,0,9,0,7,0,5,3,0,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step315196 : Forces 13 101 13 [1,10,9,0,7,0,5,3,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step315197 : Forces 13 101 13 [1,10,9,12,7,0,5,3,0,0,4,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step315198 : Forces 13 101 13 [1,10,9,0,7,12,5,3,0,0,4,2] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step315199 : Forces 13 101 13 [1,10,9,0,7,0,5,3,12,0,4,2] [] Required := by
  refine collision 0 3 6 9 20 ?_
  decide +kernel

theorem step385477 : Forces 13 101 14 [1,10,9,0,7,0,5,3,0,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step385478 : Forces 13 101 14 [1,10,9,13,7,0,5,3,0,12,4,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step385479 : Forces 13 101 14 [1,10,9,0,7,13,5,3,0,12,4,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step385480 : Forces 13 101 14 [1,10,9,0,7,0,5,3,13,12,4,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step315200 : Forces 13 101 13 [1,10,9,0,7,0,5,3,0,12,4,2] [] Required := by
  refine splitGap ?_ step385477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385478⟩, True.intro⟩, step385479⟩, True.intro⟩, True.intro⟩, step385480⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222005 : Forces 13 101 12 [1,10,9,0,7,0,5,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step315196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step315197⟩, True.intro⟩, step315198⟩, True.intro⟩, True.intro⟩, step315199⟩, step315200⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step143954 : Forces 13 101 11 [1,10,9,0,7,0,5,3,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step222005
  decide +kernel

theorem step143955 : Forces 13 101 11 [1,0,9,10,7,0,5,3,0,0,4,2] [] Required := by
  refine priced 5001 [(345,p 0x1964c4a0624e4c831441881cc3162882),(172,p 0x65325281293911cc5122082),(345,p 0x294a0a1082)] ?_
  decide +kernel

theorem step143956 : Forces 13 101 11 [1,0,9,0,7,10,5,3,0,0,4,2] [] Required := by
  refine priced 10000 [(294,p 0x1964c4a0624e2d2612929120831a3082),(1765,p 0x653252812938b10830e1882)] ?_
  decide +kernel

theorem step143957 : Forces 13 101 11 [1,0,9,0,7,0,5,3,10,0,4,2] [] Required := by
  refine priced 10002 [(667,p 0x19314918a40c51c992628f1883162882),(666,p 0xc52888c628b10830e1882)] ?_
  decide +kernel

theorem step222006 : Forces 13 101 12 [1,0,9,0,7,0,5,3,0,10,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step385481 : Forces 13 101 14 [1,11,9,0,7,0,5,3,0,10,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step385482 : Forces 13 101 14 [1,11,9,13,7,0,5,3,0,10,4,2] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step385483 : Forces 13 101 14 [1,11,9,0,7,13,5,3,0,10,4,2] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step385484 : Forces 13 101 14 [1,11,9,0,7,0,5,3,13,10,4,2] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step315201 : Forces 13 101 13 [1,11,9,0,7,0,5,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step385481 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385482⟩, True.intro⟩, step385483⟩, True.intro⟩, True.intro⟩, step385484⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222007 : Forces 13 101 12 [1,11,9,0,7,0,5,3,0,10,4,2] [] Required := by
  refine advance 0 2 ?_ step315201
  decide +kernel

theorem step222008 : Forces 13 101 12 [1,0,9,11,7,0,5,3,0,10,4,2] [] Required := by
  refine priced 28 [(2,p 0x64c4a0624e4c831441881cc3162882),(1,p 0x992941118c50e1882)] ?_
  decide +kernel

theorem step222009 : Forces 13 101 12 [1,0,9,0,7,11,5,3,0,10,4,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step222010 : Forces 13 101 12 [1,0,9,0,7,0,5,3,11,10,4,2] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step143958 : Forces 13 101 11 [1,0,9,0,7,0,5,3,0,10,4,2] [] Required := by
  refine splitGap ?_ step222006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step222007⟩, True.intro⟩, step222008⟩, True.intro⟩, step222009⟩, True.intro⟩, True.intro⟩, step222010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83083 : Forces 13 101 10 [1,0,9,0,7,0,5,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step143953 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step143954⟩, True.intro⟩, step143955⟩, True.intro⟩, step143956⟩, True.intro⟩, True.intro⟩, step143957⟩, step143958⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step83084 : Forces 13 101 10 [1,0,0,9,7,0,5,3,0,0,4,2] [] Required := by
  refine priced 10000 [(714,p 0x32c98940c49c99062883107962882),(179,p 0x32a92940949c89062873105922082),(714,p 0xa52838a1082)] ?_
  decide +kernel

theorem step83085 : Forces 13 101 10 [1,0,0,0,7,9,5,3,0,0,4,2] [] Required := by
  refine priced 50 [(2,p 0x32c98940c49c624c29252689a3082),(6,p 0x65325281638e1882),(3,p 0x10840a1082)] ?_
  decide +kernel

theorem step83086 : Forces 13 101 10 [1,0,0,0,7,0,5,3,9,0,4,2] [] Required := by
  refine priced 9997 [(833,p 0x326292314818a39324c5225962882),(417,p 0x1cc61238a1082),(417,p 0x1238a1082),(416,p 0x38a1082)] ?_
  decide +kernel

theorem step83087 : Forces 13 101 10 [1,0,0,0,7,0,5,3,0,9,4,2] [] Required := by
  refine priced 9998 [(357,p 0x19312818939524c5226962882),(357,p 0x19312818939320c51e5962882),(2143,p 0x18c61238a1082)] ?_
  decide +kernel

theorem step39872 : Forces 13 101 9 [1,0,0,0,7,0,5,3,0,0,4,2] [] Required := by
  refine splitGap ?_ step83081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step83082⟩, step83083⟩, step83084⟩, True.intro⟩, step83085⟩, True.intro⟩, True.intro⟩, step83086⟩, step83087⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17984 : Forces 13 101 8 [1,0,0,0,7,0,5,3,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step39872
  decide +kernel

theorem step17985 : Forces 13 101 8 [1,0,0,0,0,7,5,3,0,0,4,2] [] Required := by
  refine priced 10007 [(455,p 0x659312818938c4989a289a3082),(757,p 0x194c94a069248e1882),(152,p 0x194c94a069238a1082),(454,p 0x5494a459238a1082),(606,p 0x10840a1082)] ?_
  decide +kernel

theorem step17986 : Forces 13 101 8 [1,0,0,0,0,0,5,3,7,0,4,2] [] Required := by
  refine priced 10002 [(133,p 0x64c52462903147329a67962882),(334,p 0x64c524629031472699e5962882),(333,p 0x64c524629031472689e5922082),(467,p 0x2259248e1882),(1200,p 0x59238a1082)] ?_
  decide +kernel

theorem step17987 : Forces 13 101 8 [1,0,0,0,0,0,5,3,0,7,4,2] [] Required := by
  refine priced 9999 [(714,p 0x32625031272689e5962882),(715,p 0x25292259238a1082),(714,p 0x1e59238a1082),(714,p 0x59238a1082),(714,p 0x59218c6)] ?_
  decide +kernel

theorem step3187 : Forces 13 101 6 [1,0,0,0,0,0,0,3,5,0,4,2] [] Required := by
  refine priced 9999 [(179,p 0xc98a48c520aa699a6962882),(178,p 0xc98a48c520aa689a5962882),(179,p 0xc98a48c5209a689a5962882),(357,p 0xc98a48c5209a689a5922082),(178,p 0xc98a48c5209a679a5922082),(536,p 0x89a59238a1082),(714,p 0x1a59238a1082)] ?_
  decide +kernel

theorem step3188 : Forces 13 101 6 [1,0,0,0,0,0,0,3,0,5,4,2] [] Required := by
  refine priced 10000 [(556,p 0x64c4a09a289a6922082),(555,p 0x64c4a09a289a5922082),(556,p 0x89a59238a1082),(1111,p 0x79a59238a1082)] ?_
  decide +kernel

theorem step969 : Forces 13 101 5 [1,0,0,0,0,0,0,0,3,0,0,2] [4] Required := by
  refine priced 18 [(1,p 0x6593149329a689e5962882),(1,p 0x6593149269a279a4922082),(1,p 0x19314a2689e69638e1882)] ?_
  decide +kernel

theorem step8315 : Forces 13 101 7 [1,4,0,0,0,0,0,0,3,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x32c98a4994d344f2c518828c2),(1,p 0x32c98a4934d13cd24418820c2),(1,p 0xc98a51344f34b1c318818c2)] ?_
  decide +kernel

theorem step17988 : Forces 13 101 8 [1,4,6,0,0,0,0,0,3,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca69a278a41852082902),(1,p 0x1964c5249a689e68841842082102),(1,p 0x64c5289a279a2908)] ?_
  decide +kernel

theorem step17989 : Forces 13 101 8 [1,4,6,7,0,0,0,0,3,0,0,2] [] Required := by
  refine priced 40 [(1,p 0xcb262926533cd18a40a51852882942),(1,p 0x1964c524aa679a2948),(2,p 0x1954a5249a679a2948),(7,p 0x1954a52499e79a2948),(3,p 0x65529492679e294a)] ?_
  decide +kernel

theorem step39873 : Forces 13 101 9 [1,4,6,0,7,0,0,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262926534c831478a41852082902),(1,p 0xcb262924d344731468841842082102),(1,p 0x3262944d13c63142908)] ?_
  decide +kernel

theorem step39874 : Forces 13 101 9 [1,4,6,8,7,0,0,0,3,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb262926534c83143988),(1,p 0xcb262924d34473143188),(1,p 0x19314a2689e318a)] ?_
  decide +kernel

theorem step39875 : Forces 13 101 9 [1,4,6,0,7,8,0,0,3,0,0,2] [] Required := by
  refine priced 9999 [(769,p 0x65931492a992730739468c41852082902),(2308,p 0x32a94a4933c73982108)] ?_
  decide +kernel

theorem step83088 : Forces 13 101 10 [1,4,6,0,7,0,8,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step83089 : Forces 13 101 10 [1,4,6,9,7,0,8,0,3,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step83090 : Forces 13 101 10 [1,4,6,0,7,9,8,0,3,0,0,2] [] Required := by
  refine priced 11 [(1,p 0x1964c524a92838941868a41852082902),(2,p 0x32a94a4894202108),(1,p 0x5ad6)] ?_
  decide +kernel

theorem step83091 : Forces 13 101 10 [1,4,6,0,7,0,8,9,3,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a48c520528e4c931468c41852082902)] ?_
  decide +kernel

theorem step83092 : Forces 13 101 10 [1,4,6,0,7,0,8,0,3,9,0,2] [] Required := by
  refine priced 10000 [(1111,p 0x3262d431692a520e4c731468a41852082902),(1111,p 0x18b588420318c),(556,p 0xc5ac318c)] ?_
  decide +kernel

theorem step83093 : Forces 13 101 10 [1,4,6,0,7,0,8,0,3,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step39876 : Forces 13 101 9 [1,4,6,0,7,0,8,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83089⟩, True.intro⟩, step83090⟩, True.intro⟩, step83091⟩, True.intro⟩, step83092⟩, step83093⟩, True.intro⟩
  decide +kernel

theorem step39877 : Forces 13 101 9 [1,4,6,0,7,0,0,8,3,0,0,2] [] Required := by
  refine collision 0 3 7 9 11 ?_
  decide +kernel

theorem step39878 : Forces 13 101 9 [1,4,6,0,7,0,0,0,3,8,0,2] [] Required := by
  refine collision 0 3 8 10 11 ?_
  decide +kernel

theorem step39879 : Forces 13 101 9 [1,4,6,0,7,0,0,0,3,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step17990 : Forces 13 101 8 [1,4,6,0,7,0,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step39873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39874⟩, True.intro⟩, step39875⟩, step39876⟩, step39877⟩, True.intro⟩, step39878⟩, step39879⟩, True.intro⟩
  decide +kernel

theorem step39880 : Forces 13 101 9 [1,4,6,0,0,7,0,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629265324e62278a41852082902),(1,p 0xcb262924d320e61e68841842082102),(1,p 0x3262944d11ce61a2908)] ?_
  decide +kernel

theorem step39881 : Forces 13 101 9 [1,4,6,8,0,7,0,0,3,0,0,2] [] Required := by
  refine priced 10001 [(930,p 0x65931492a992730f18a40c51852882942),(233,p 0xcb262925511ce61a2948),(697,p 0x32a94a493447398294a),(233,p 0x32a94a4933c7398294a)] ?_
  decide +kernel

theorem step39882 : Forces 13 101 9 [1,4,6,0,8,7,0,0,3,0,0,2] [] Required := by
  refine priced 10000 [(769,p 0x65931492a992730739468c41852082902),(1923,p 0x32a94a4933c73982108),(385,p 0xcaa52924c739c2108),(385,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step83094 : Forces 13 101 10 [1,4,6,0,0,7,8,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step83095 : Forces 13 101 10 [1,4,6,9,0,7,8,0,3,0,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step83096 : Forces 13 101 10 [1,4,6,0,9,7,8,0,3,0,0,2] [] Required := by
  refine priced 10006 [(556,p 0x32c98a499290712830941478e41862083102),(555,p 0xcaa52924c841c2108),(1667,p 0x32a94a4884202108),(555,p 0x62d6)] ?_
  decide +kernel

theorem step83097 : Forces 13 101 10 [1,4,6,0,0,7,8,9,3,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x65529491a2108)] ?_
  decide +kernel

theorem step83098 : Forces 13 101 10 [1,4,6,0,0,7,8,0,3,9,0,2] [] Required := by
  refine priced 10003 [(333,p 0x3262d431692a520e25061e68c41852082902),(223,p 0x3262d431692a520e25061e58841842082102),(1111,p 0x19316a18b49525071e58841842082102),(1666,p 0x294a)] ?_
  decide +kernel

theorem step83099 : Forces 13 101 10 [1,4,6,0,0,7,8,0,3,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step39883 : Forces 13 101 9 [1,4,6,0,0,7,8,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83095⟩, step83096⟩, True.intro⟩, True.intro⟩, step83097⟩, True.intro⟩, step83098⟩, step83099⟩, True.intro⟩
  decide +kernel

theorem step39884 : Forces 13 101 9 [1,4,6,0,0,7,0,8,3,0,0,2] [] Required := by
  refine collision 0 3 7 9 11 ?_
  decide +kernel

theorem step39885 : Forces 13 101 9 [1,4,6,0,0,7,0,0,3,8,0,2] [] Required := by
  refine collision 0 3 8 10 11 ?_
  decide +kernel

theorem step39886 : Forces 13 101 9 [1,4,6,0,0,7,0,0,3,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step17991 : Forces 13 101 8 [1,4,6,0,0,7,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step39880 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39881⟩, step39882⟩, True.intro⟩, step39883⟩, step39884⟩, True.intro⟩, step39885⟩, step39886⟩, True.intro⟩
  decide +kernel

theorem step39887 : Forces 13 101 9 [1,4,6,0,0,0,7,0,3,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c9a278a41852082902),(1,p 0xcb262924c941c89e68841842082102),(1,p 0x3262944c841c79a2908)] ?_
  decide +kernel

theorem step39888 : Forces 13 101 9 [1,4,6,8,0,0,7,0,3,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1964c52499283913c52902946),(1,p 0x1964a52499283913c52902946)] ?_
  decide +kernel

theorem step83100 : Forces 13 101 10 [1,4,6,0,8,0,7,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step83101 : Forces 13 101 10 [1,4,6,9,8,0,7,0,3,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step315202 : Forces 13 101 13 [1,4,6,0,8,9,7,0,3,0,0,2] [12] Required := by
  refine priced 18 [(1,p 0x32c98a499250712830841478a41852082902),(1,p 0x1964c524992838841868841842082102),(1,p 0x3262944c841c2908)] ?_
  decide +kernel

theorem step315203 : Forces 13 101 13 [1,4,6,12,8,9,7,0,3,0,0,2] [] Required := by
  refine priced 18 [(1,p 0x1964c524c928389418420a),(1,p 0xcb262924c941c420c),(1,p 0x19314a26420e)] ?_
  decide +kernel

theorem step315204 : Forces 13 101 13 [1,4,6,0,8,9,7,12,3,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314916a40a51c68a41852082902)] ?_
  decide +kernel

theorem step315205 : Forces 13 101 13 [1,4,6,0,8,9,7,0,3,12,0,2] [] Required := by
  refine priced 9998 [(526,p 0x19316a18b499290714830941478e41862083102),(263,p 0x18b5894202108),(2369,p 0x18b5884202108),(263,p 0xc5ac4210)] ?_
  decide +kernel

theorem step385485 : Forces 13 101 14 [1,4,6,0,8,9,7,0,3,0,12,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step385486 : Forces 13 101 14 [1,4,6,13,8,9,7,0,3,0,12,2] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step385487 : Forces 13 101 14 [1,4,6,0,8,9,7,13,3,0,12,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step385488 : Forces 13 101 14 [1,4,6,0,8,9,7,0,3,13,12,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step315206 : Forces 13 101 13 [1,4,6,0,8,9,7,0,3,0,12,2] [] Required := by
  refine splitGap ?_ step385485 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step385486⟩, True.intro⟩, True.intro⟩, True.intro⟩, step385487⟩, True.intro⟩, step385488⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step222011 : Forces 13 101 12 [1,4,6,0,8,9,7,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step315202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step315203⟩, True.intro⟩, True.intro⟩, True.intro⟩, step315204⟩, True.intro⟩, step315205⟩, step315206⟩, True.intro⟩
  decide +kernel

theorem step143959 : Forces 13 101 11 [1,4,6,0,8,9,7,0,3,0,0,2] [] Required := by
  refine advance 0 3 ?_ step222011
  decide +kernel

theorem step83102 : Forces 13 101 10 [1,4,6,0,8,9,7,0,3,0,0,2] [] Required := by
  refine advance 1 3 ?_ step143959
  decide +kernel

theorem step83103 : Forces 13 101 10 [1,4,6,0,8,0,7,9,3,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a48c520528e4c931468c41852082902)] ?_
  decide +kernel

theorem step83104 : Forces 13 101 10 [1,4,6,0,8,0,7,0,3,9,0,2] [] Required := by
  refine priced 10000 [(1111,p 0x3262d431692a520e4c731468a41852082902),(1111,p 0x18b588420318c),(556,p 0xc5ac318c)] ?_
  decide +kernel

theorem step83105 : Forces 13 101 10 [1,4,6,0,8,0,7,0,3,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step39889 : Forces 13 101 9 [1,4,6,0,8,0,7,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83101⟩, True.intro⟩, step83102⟩, True.intro⟩, step83103⟩, True.intro⟩, step83104⟩, step83105⟩, True.intro⟩
  decide +kernel

theorem step83106 : Forces 13 101 10 [1,4,6,0,0,8,7,0,3,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e25062278a41852082902),(1,p 0x6593149264a0e21061e68841842082102),(1,p 0xc98a51321071a2908)] ?_
  decide +kernel

theorem step83107 : Forces 13 101 10 [1,4,6,9,0,8,7,0,3,0,0,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step83108 : Forces 13 101 10 [1,4,6,0,9,8,7,0,3,0,0,2] [] Required := by
  refine priced 10000 [(909,p 0x1964c524a92838941868a41852082902),(1818,p 0x32a94a4894202108),(455,p 0x62d6)] ?_
  decide +kernel

theorem step83109 : Forces 13 101 10 [1,4,6,0,0,8,7,9,3,0,0,2] [] Required := by
  refine priced 2 [(1,p 0x65529491a2108)] ?_
  decide +kernel

theorem step83110 : Forces 13 101 10 [1,4,6,0,0,8,7,0,3,9,0,2] [] Required := by
  refine priced 10003 [(333,p 0x3262d431692a520e25061e68c41852082902),(223,p 0x3262d431692a520e25061e58841842082102),(1111,p 0x19316a18b49525071e58841842082102),(1666,p 0x294a)] ?_
  decide +kernel

theorem step83111 : Forces 13 101 10 [1,4,6,0,0,8,7,0,3,0,9,2] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step39890 : Forces 13 101 9 [1,4,6,0,0,8,7,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step83106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step83107⟩, step83108⟩, True.intro⟩, True.intro⟩, step83109⟩, True.intro⟩, step83110⟩, step83111⟩, True.intro⟩
  decide +kernel

theorem step39891 : Forces 13 101 9 [1,4,6,0,0,0,7,8,3,0,0,2] [] Required := by
  refine collision 0 3 7 9 11 ?_
  decide +kernel

theorem step39892 : Forces 13 101 9 [1,4,6,0,0,0,7,0,3,8,0,2] [] Required := by
  refine collision 0 3 8 10 11 ?_
  decide +kernel

theorem step39893 : Forces 13 101 9 [1,4,6,0,0,0,7,0,3,0,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step17992 : Forces 13 101 8 [1,4,6,0,0,0,7,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step39887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step39888⟩, step39889⟩, step39890⟩, True.intro⟩, step39891⟩, True.intro⟩, step39892⟩, step39893⟩, True.intro⟩
  decide +kernel

theorem step17993 : Forces 13 101 8 [1,4,6,0,0,0,0,7,3,0,0,2] [] Required := by
  refine collision 1 3 7 9 10 ?_
  decide +kernel

theorem step17994 : Forces 13 101 8 [1,4,6,0,0,0,0,0,3,7,0,2] [] Required := by
  refine collision 1 3 8 10 10 ?_
  decide +kernel

theorem step17995 : Forces 13 101 8 [1,4,6,0,0,0,0,0,3,0,7,2] [] Required := by
  refine priced 1 [(1,p 0xa52889e6962108)] ?_
  decide +kernel

theorem step8316 : Forces 13 101 7 [1,4,6,0,0,0,0,0,3,0,0,2] [] Required := by
  refine splitGap ?_ step17988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step17989⟩, step17990⟩, step17991⟩, step17992⟩, step17993⟩, True.intro⟩, step17994⟩, step17995⟩, True.intro⟩
  decide +kernel

theorem step17996 : Forces 13 101 8 [1,4,0,6,0,0,0,0,3,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1964c524ca69a239482c518828c2),(1,p 0x1964c5249a689e314824418820c2),(1,p 0x64c5289a279a29481c318818c2)] ?_
  decide +kernel

theorem step17997 : Forces 13 101 8 [1,4,7,6,0,0,0,0,3,0,0,2] [] Required := by
  refine priced 40 [(1,p 0xcb262926533cd18a40a51852882942),(1,p 0x1964c524aa679a2948),(2,p 0x1954a5249a679a2948),(7,p 0x1954a52499e79a2948),(3,p 0x65529492679e294a)] ?_
  decide +kernel

end Pure13L101
