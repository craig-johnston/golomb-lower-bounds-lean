import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step38638 : Forces 13 101 9 [1,0,0,0,5,0,3,7,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step219348 : Forces 13 101 12 [1,8,0,0,5,0,3,7,0,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step312393 : Forces 13 101 13 [1,8,11,0,5,0,3,7,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step383338 : Forces 13 101 14 [1,8,11,12,5,0,3,7,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step383339 : Forces 13 101 14 [1,8,11,12,5,13,3,7,0,0,4,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step383340 : Forces 13 101 14 [1,8,11,12,5,0,3,7,13,0,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step383341 : Forces 13 101 14 [1,8,11,12,5,0,3,7,0,13,4,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step312394 : Forces 13 101 13 [1,8,11,12,5,0,3,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step383338 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383339⟩, True.intro⟩, True.intro⟩, step383340⟩, step383341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312395 : Forces 13 101 13 [1,8,11,0,5,12,3,7,0,0,4,2] [] Required := by
  refine collision 0 3 4 7 20 ?_
  decide +kernel

theorem step312396 : Forces 13 101 13 [1,8,11,0,5,0,3,7,12,0,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step383342 : Forces 13 101 14 [1,8,11,0,5,0,3,7,0,12,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step383343 : Forces 13 101 14 [1,8,11,13,5,0,3,7,0,12,4,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step383344 : Forces 13 101 14 [1,8,11,0,5,13,3,7,0,12,4,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step383345 : Forces 13 101 14 [1,8,11,0,5,0,3,7,13,12,4,2] [] Required := by
  refine collision 0 3 7 9 20 ?_
  decide +kernel

theorem step312397 : Forces 13 101 13 [1,8,11,0,5,0,3,7,0,12,4,2] [] Required := by
  refine splitGap ?_ step383342 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383343⟩, True.intro⟩, step383344⟩, True.intro⟩, True.intro⟩, step383345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219349 : Forces 13 101 12 [1,8,11,0,5,0,3,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step312393 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312394⟩, True.intro⟩, step312395⟩, True.intro⟩, True.intro⟩, step312396⟩, step312397⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312398 : Forces 13 101 13 [1,8,0,11,5,0,3,7,0,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step383346 : Forces 13 101 14 [1,8,12,11,5,0,3,7,0,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step383347 : Forces 13 101 14 [1,8,12,11,5,13,3,7,0,0,4,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step383348 : Forces 13 101 14 [1,8,12,11,5,0,3,7,13,0,4,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step421679 : Forces 13 101 15 [1,8,12,11,5,0,3,7,0,13,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step421680 : Forces 13 101 15 [1,8,12,11,5,14,3,7,0,13,4,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step421681 : Forces 13 101 15 [1,8,12,11,5,0,3,7,14,13,4,2] [] Required := by
  refine collision 1 4 8 11 31 ?_
  decide +kernel

theorem step383349 : Forces 13 101 14 [1,8,12,11,5,0,3,7,0,13,4,2] [] Required := by
  refine splitGap ?_ step421679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421680⟩, True.intro⟩, True.intro⟩, step421681⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312399 : Forces 13 101 13 [1,8,12,11,5,0,3,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step383346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383347⟩, True.intro⟩, True.intro⟩, step383348⟩, step383349⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312400 : Forces 13 101 13 [1,8,0,11,5,12,3,7,0,0,4,2] [] Required := by
  refine priced 9999 [(476,p 0x65931281893894984a4a3c518828c2),(476,p 0x194c94a04a4e24318818c2),(953,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step312401 : Forces 13 101 13 [1,8,0,11,5,0,3,7,12,0,4,2] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e4c931441883c518828c2),(416,p 0xc98a48c520628e4c931441882c518828c2)] ?_
  decide +kernel

theorem step312402 : Forces 13 101 13 [1,8,0,11,5,0,3,7,0,12,4,2] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step219350 : Forces 13 101 12 [1,8,0,11,5,0,3,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step312398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312399⟩, True.intro⟩, True.intro⟩, step312400⟩, True.intro⟩, True.intro⟩, step312401⟩, step312402⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219351 : Forces 13 101 12 [1,8,0,0,5,11,3,7,0,0,4,2] [] Required := by
  refine priced 33 [(1,p 0x1964c4a0624e29261292912c518828c2),(6,p 0x653252812938b24318818c2)] ?_
  decide +kernel

theorem step219352 : Forces 13 101 12 [1,8,0,0,5,0,3,7,11,0,4,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992629134518828c2)] ?_
  decide +kernel

theorem step312403 : Forces 13 101 13 [1,8,0,0,5,0,3,7,0,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step383350 : Forces 13 101 14 [1,8,12,0,5,0,3,7,0,11,4,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step421682 : Forces 13 101 15 [1,8,12,13,5,0,3,7,0,11,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step421683 : Forces 13 101 15 [1,8,12,13,5,14,3,7,0,11,4,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step421684 : Forces 13 101 15 [1,8,12,13,5,0,3,7,14,11,4,2] [] Required := by
  refine collision 2 4 8 10 25 ?_
  decide +kernel

theorem step383351 : Forces 13 101 14 [1,8,12,13,5,0,3,7,0,11,4,2] [] Required := by
  refine splitGap ?_ step421682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421683⟩, True.intro⟩, True.intro⟩, step421684⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step383352 : Forces 13 101 14 [1,8,12,0,5,13,3,7,0,11,4,2] [] Required := by
  refine collision 0 3 4 7 21 ?_
  decide +kernel

theorem step383353 : Forces 13 101 14 [1,8,12,0,5,0,3,7,13,11,4,2] [] Required := by
  refine collision 1 3 7 9 20 ?_
  decide +kernel

theorem step312404 : Forces 13 101 13 [1,8,12,0,5,0,3,7,0,11,4,2] [] Required := by
  refine splitGap ?_ step383350 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383351⟩, True.intro⟩, step383352⟩, True.intro⟩, True.intro⟩, step383353⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312405 : Forces 13 101 13 [1,8,0,12,5,0,3,7,0,11,4,2] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step312406 : Forces 13 101 13 [1,8,0,0,5,12,3,7,0,11,4,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step312407 : Forces 13 101 13 [1,8,0,0,5,0,3,7,12,11,4,2] [] Required := by
  refine priced 5002 [(469,p 0x990628f2c518828c2),(156,p 0x88e628b1c318818c2)] ?_
  decide +kernel

theorem step219353 : Forces 13 101 12 [1,8,0,0,5,0,3,7,0,11,4,2] [] Required := by
  refine splitGap ?_ step312403 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312404⟩, step312405⟩, True.intro⟩, step312406⟩, True.intro⟩, True.intro⟩, step312407⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141561 : Forces 13 101 11 [1,8,0,0,5,0,3,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step219348 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219349⟩, step219350⟩, True.intro⟩, step219351⟩, True.intro⟩, True.intro⟩, step219352⟩, step219353⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80965 : Forces 13 101 10 [1,8,0,0,5,0,3,7,0,0,4,2] [] Required := by
  refine advance 6 8 ?_ step141561
  decide +kernel

theorem step38639 : Forces 13 101 9 [1,8,0,0,5,0,3,7,0,0,4,2] [] Required := by
  refine advance 0 2 ?_ step80965
  decide +kernel

theorem step80966 : Forces 13 101 10 [1,0,8,0,5,0,3,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step80967 : Forces 13 101 10 [1,9,8,0,5,0,3,7,0,0,4,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step80968 : Forces 13 101 10 [1,0,8,9,5,0,3,7,0,0,4,2] [] Required := by
  refine priced 10004 [(417,p 0x1964c4a0624e4c831441881cc3162882),(625,p 0xcb25250252722418a1cc4162882),(208,p 0x1925290e1882),(417,p 0xa1082)] ?_
  decide +kernel

theorem step80969 : Forces 13 101 10 [1,0,8,0,5,9,3,7,0,0,4,2] [] Required := by
  refine priced 10002 [(152,p 0x1964c4a0624e312614929320831e3882),(252,p 0x1964c4a0624e312612929120831a3082),(1263,p 0x32992940910830e1882),(303,p 0x4a5210840a1082)] ?_
  decide +kernel

theorem step80970 : Forces 13 101 10 [1,0,8,0,5,0,3,7,9,0,4,2] [] Required := by
  refine priced 9998 [(625,p 0x19314918a40c51c99262911c83162882),(208,p 0x19314918a40c51c992628d1483162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step219354 : Forces 13 101 12 [1,0,8,0,5,0,3,7,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step421685 : Forces 13 101 15 [1,11,8,0,5,0,3,7,0,9,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step421686 : Forces 13 101 15 [1,11,8,14,5,0,3,7,0,9,4,2] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step421687 : Forces 13 101 15 [1,11,8,0,5,14,3,7,0,9,4,2] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step421688 : Forces 13 101 15 [1,11,8,0,5,0,3,7,14,9,4,2] [] Required := by
  refine priced 9999 [(833,p 0x4c831478a41852082902),(417,p 0x1120c5162906)] ?_
  decide +kernel

theorem step383354 : Forces 13 101 14 [1,11,8,0,5,0,3,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step421685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421686⟩, True.intro⟩, step421687⟩, True.intro⟩, True.intro⟩, step421688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312408 : Forces 13 101 13 [1,11,8,0,5,0,3,7,0,9,4,2] [] Required := by
  refine advance 9 11 ?_ step383354
  decide +kernel

theorem step219355 : Forces 13 101 12 [1,11,8,0,5,0,3,7,0,9,4,2] [] Required := by
  refine advance 0 2 ?_ step312408
  decide +kernel

theorem step219356 : Forces 13 101 12 [1,0,8,11,5,0,3,7,0,9,4,2] [] Required := by
  refine priced 9998 [(714,p 0x64c4a0624e4c831441881cc3162882),(715,p 0x4a521cc60e1882)] ?_
  decide +kernel

theorem step219357 : Forces 13 101 12 [1,0,8,0,5,11,3,7,0,9,4,2] [] Required := by
  refine priced 9998 [(571,p 0x64c4a0624e29261292911c83162882),(1286,p 0x12948910830e1882),(143,p 0x25290a1082)] ?_
  decide +kernel

theorem step219358 : Forces 13 101 12 [1,0,8,0,5,0,3,7,11,9,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step141562 : Forces 13 101 11 [1,0,8,0,5,0,3,7,0,9,4,2] [] Required := by
  refine splitGap ?_ step219354 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step219355⟩, True.intro⟩, step219356⟩, True.intro⟩, step219357⟩, True.intro⟩, True.intro⟩, step219358⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80971 : Forces 13 101 10 [1,0,8,0,5,0,3,7,0,9,4,2] [] Required := by
  refine advance 6 8 ?_ step141562
  decide +kernel

theorem step38640 : Forces 13 101 9 [1,0,8,0,5,0,3,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step80966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80967⟩, True.intro⟩, step80968⟩, True.intro⟩, step80969⟩, True.intro⟩, True.intro⟩, step80970⟩, step80971⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38641 : Forces 13 101 9 [1,0,0,8,5,0,3,7,0,0,4,2] [] Required := by
  refine priced 33 [(2,p 0x32c98940c49c99062883107962882),(1,p 0x32c94940949c89062883105962882),(2,p 0xa52838a1082)] ?_
  decide +kernel

theorem step38642 : Forces 13 101 9 [1,0,0,0,5,8,3,7,0,0,4,2] [] Required := by
  refine priced 100 [(3,p 0x32c98940c49c624c31252a9a24082),(1,p 0xca64a5025271a38e1882),(13,p 0x65325281638e1882),(1,p 0x55325281638a1082)] ?_
  decide +kernel

theorem step38643 : Forces 13 101 9 [1,0,0,0,5,0,3,7,8,0,4,2] [] Required := by
  refine priced 9997 [(98,p 0x326292314818a39930c52689e3882),(686,p 0x326292314818a39324c51e6962882),(1569,p 0x38a1082)] ?_
  decide +kernel

theorem step80972 : Forces 13 101 10 [1,0,0,0,5,0,3,7,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x19312812939320c51e5962882),(1,p 0x1925281293911cc51a4922082),(1,p 0x992940f18c51638e1882)] ?_
  decide +kernel

theorem step80973 : Forces 13 101 10 [1,9,0,0,5,0,3,7,0,8,4,2] [] Required := by
  refine collision 0 2 6 8 10 ?_
  decide +kernel

theorem step219359 : Forces 13 101 12 [1,0,9,0,5,0,3,7,0,8,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f1483162882),(1,p 0xc92940949c88e628d1083122082),(1,p 0x1325281e318a14840e1882)] ?_
  decide +kernel

theorem step219360 : Forces 13 101 12 [1,11,9,0,5,0,3,7,0,8,4,2] [] Required := by
  refine collision 0 2 9 11 12 ?_
  decide +kernel

theorem step219361 : Forces 13 101 12 [1,0,9,11,5,0,3,7,0,8,4,2] [] Required := by
  refine priced 9998 [(714,p 0x64c4a0624e4c831441881cc3162882),(715,p 0x4a521cc60e1882)] ?_
  decide +kernel

theorem step219362 : Forces 13 101 12 [1,0,9,0,5,11,3,7,0,8,4,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step219363 : Forces 13 101 12 [1,0,9,0,5,0,3,7,11,8,4,2] [] Required := by
  refine priced 18 [(1,p 0x990628f1483162882),(1,p 0x88e628d1083122082),(1,p 0x1e318a14840e1882)] ?_
  decide +kernel

theorem step141563 : Forces 13 101 11 [1,0,9,0,5,0,3,7,0,8,4,2] [] Required := by
  refine splitGap ?_ step219359 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step219360⟩, True.intro⟩, step219361⟩, True.intro⟩, step219362⟩, True.intro⟩, True.intro⟩, step219363⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80974 : Forces 13 101 10 [1,0,9,0,5,0,3,7,0,8,4,2] [] Required := by
  refine advance 6 8 ?_ step141563
  decide +kernel

theorem step80975 : Forces 13 101 10 [1,0,0,9,5,0,3,7,0,8,4,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step80976 : Forces 13 101 10 [1,0,0,0,5,9,3,7,0,8,4,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step80977 : Forces 13 101 10 [1,0,0,0,5,0,3,7,9,8,4,2] [] Required := by
  refine priced 18 [(1,p 0x1320c51e5962882),(1,p 0x111cc51a4922082),(1,p 0xf18c51638e1882)] ?_
  decide +kernel

theorem step38644 : Forces 13 101 9 [1,0,0,0,5,0,3,7,0,8,4,2] [] Required := by
  refine splitGap ?_ step80972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80973⟩, step80974⟩, step80975⟩, True.intro⟩, step80976⟩, True.intro⟩, True.intro⟩, step80977⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step17367 : Forces 13 101 8 [1,0,0,0,5,0,3,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step38638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38639⟩, step38640⟩, step38641⟩, True.intro⟩, step38642⟩, True.intro⟩, True.intro⟩, step38643⟩, step38644⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38645 : Forces 13 101 9 [1,0,0,0,5,0,3,0,7,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839320c51e5962882),(1,p 0x64c52499283911cc51a4922082),(1,p 0xc528990838f18c51638e1882)] ?_
  decide +kernel

theorem step141564 : Forces 13 101 11 [1,8,0,0,5,0,3,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step219364 : Forces 13 101 12 [1,8,10,0,5,0,3,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step312409 : Forces 13 101 13 [1,8,10,11,5,0,3,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step312410 : Forces 13 101 13 [1,8,10,11,5,12,3,0,7,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step312411 : Forces 13 101 13 [1,8,10,11,5,0,3,12,7,0,4,2] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step312412 : Forces 13 101 13 [1,8,10,11,5,0,3,0,7,12,4,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step219365 : Forces 13 101 12 [1,8,10,11,5,0,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step312409 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312410⟩, True.intro⟩, step312411⟩, True.intro⟩, step312412⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219366 : Forces 13 101 12 [1,8,10,0,5,11,3,0,7,0,4,2] [] Required := by
  refine collision 0 3 4 7 19 ?_
  decide +kernel

theorem step219367 : Forces 13 101 12 [1,8,10,0,5,0,3,11,7,0,4,2] [] Required := by
  refine collision 1 3 7 9 18 ?_
  decide +kernel

theorem step219368 : Forces 13 101 12 [1,8,10,0,5,0,3,0,7,11,4,2] [] Required := by
  refine collision 1 3 8 10 18 ?_
  decide +kernel

theorem step141565 : Forces 13 101 11 [1,8,10,0,5,0,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step219364 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219365⟩, True.intro⟩, step219366⟩, True.intro⟩, step219367⟩, True.intro⟩, step219368⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219369 : Forces 13 101 12 [1,8,0,10,5,0,3,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step312413 : Forces 13 101 13 [1,8,11,10,5,0,3,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step312414 : Forces 13 101 13 [1,8,11,10,5,12,3,0,7,0,4,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step312415 : Forces 13 101 13 [1,8,11,10,5,0,3,12,7,0,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step312416 : Forces 13 101 13 [1,8,11,10,5,0,3,0,7,12,4,2] [] Required := by
  refine collision 1 3 8 10 19 ?_
  decide +kernel

theorem step219370 : Forces 13 101 12 [1,8,11,10,5,0,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step312413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312414⟩, True.intro⟩, step312415⟩, True.intro⟩, step312416⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312417 : Forces 13 101 13 [1,8,0,10,5,11,3,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step312418 : Forces 13 101 13 [1,8,12,10,5,11,3,0,7,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step312419 : Forces 13 101 13 [1,8,0,10,5,11,3,12,7,0,4,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step312420 : Forces 13 101 13 [1,8,0,10,5,11,3,0,7,12,4,2] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step219371 : Forces 13 101 12 [1,8,0,10,5,11,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step312417 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312419⟩, True.intro⟩, step312420⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219372 : Forces 13 101 12 [1,8,0,10,5,0,3,11,7,0,4,2] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520628e4c931441883c518828c2),(208,p 0xc98a48c520628e4c831439882c518828c2)] ?_
  decide +kernel

theorem step219373 : Forces 13 101 12 [1,8,0,10,5,0,3,0,7,11,4,2] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step141566 : Forces 13 101 11 [1,8,0,10,5,0,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step219369 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219370⟩, True.intro⟩, True.intro⟩, step219371⟩, True.intro⟩, step219372⟩, True.intro⟩, step219373⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219374 : Forces 13 101 12 [1,8,0,0,5,10,3,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step312421 : Forces 13 101 13 [1,8,11,0,5,10,3,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step312422 : Forces 13 101 13 [1,8,11,12,5,10,3,0,7,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step312423 : Forces 13 101 13 [1,8,11,0,5,10,3,12,7,0,4,2] [] Required := by
  refine collision 1 3 7 9 19 ?_
  decide +kernel

theorem step312424 : Forces 13 101 13 [1,8,11,0,5,10,3,0,7,12,4,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step219375 : Forces 13 101 12 [1,8,11,0,5,10,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step312421 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312422⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312423⟩, True.intro⟩, step312424⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312425 : Forces 13 101 13 [1,8,0,11,5,10,3,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step312426 : Forces 13 101 13 [1,8,12,11,5,10,3,0,7,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step312427 : Forces 13 101 13 [1,8,0,11,5,10,3,12,7,0,4,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step312428 : Forces 13 101 13 [1,8,0,11,5,10,3,0,7,12,4,2] [] Required := by
  refine collision 4 7 9 12 18 ?_
  decide +kernel

theorem step219376 : Forces 13 101 12 [1,8,0,11,5,10,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step312425 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312426⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312427⟩, True.intro⟩, step312428⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219377 : Forces 13 101 12 [1,8,0,0,5,10,3,11,7,0,4,2] [] Required := by
  refine collision 4 7 7 9 18 ?_
  decide +kernel

theorem step219378 : Forces 13 101 12 [1,8,0,0,5,10,3,0,7,11,4,2] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step141567 : Forces 13 101 11 [1,8,0,0,5,10,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step219374 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219375⟩, step219376⟩, True.intro⟩, True.intro⟩, True.intro⟩, step219377⟩, True.intro⟩, step219378⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141568 : Forces 13 101 11 [1,8,0,0,5,0,3,10,7,0,4,2] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c99262913c518828c2),(416,p 0x19314918a40c51c992628f34518828c2)] ?_
  decide +kernel

theorem step141569 : Forces 13 101 11 [1,8,0,0,5,0,3,0,7,10,4,2] [] Required := by
  refine priced 4 [(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step80978 : Forces 13 101 10 [1,8,0,0,5,0,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step141564 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step141565⟩, step141566⟩, True.intro⟩, step141567⟩, True.intro⟩, step141568⟩, True.intro⟩, step141569⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38646 : Forces 13 101 9 [1,8,0,0,5,0,3,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step80978
  decide +kernel

theorem step80979 : Forces 13 101 10 [1,0,8,0,5,0,3,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f1483162882),(1,p 0x3262924c941c88e628d1083122082),(1,p 0x18a51321071e318a14840e1882)] ?_
  decide +kernel

theorem step219379 : Forces 13 101 12 [1,9,8,0,5,0,3,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step312429 : Forces 13 101 13 [1,9,8,11,5,0,3,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step312430 : Forces 13 101 13 [1,9,8,11,5,12,3,0,7,0,4,2] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step312431 : Forces 13 101 13 [1,9,8,11,5,0,3,12,7,0,4,2] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step312432 : Forces 13 101 13 [1,9,8,11,5,0,3,0,7,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step219380 : Forces 13 101 12 [1,9,8,11,5,0,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step312429 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312430⟩, True.intro⟩, step312431⟩, True.intro⟩, step312432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312433 : Forces 13 101 13 [1,9,8,0,5,11,3,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step312434 : Forces 13 101 13 [1,9,8,12,5,11,3,0,7,0,4,2] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step312435 : Forces 13 101 13 [1,9,8,0,5,11,3,12,7,0,4,2] [] Required := by
  refine collision 4 7 7 9 19 ?_
  decide +kernel

theorem step312436 : Forces 13 101 13 [1,9,8,0,5,11,3,0,7,12,4,2] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step219381 : Forces 13 101 12 [1,9,8,0,5,11,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step312433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step312434⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312435⟩, True.intro⟩, step312436⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219382 : Forces 13 101 12 [1,9,8,0,5,0,3,11,7,0,4,2] [] Required := by
  refine collision 0 3 7 9 18 ?_
  decide +kernel

theorem step219383 : Forces 13 101 12 [1,9,8,0,5,0,3,0,7,11,4,2] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step141570 : Forces 13 101 11 [1,9,8,0,5,0,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step219379 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step219380⟩, True.intro⟩, step219381⟩, True.intro⟩, step219382⟩, True.intro⟩, step219383⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80980 : Forces 13 101 10 [1,9,8,0,5,0,3,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step141570
  decide +kernel

theorem step80981 : Forces 13 101 10 [1,0,8,9,5,0,3,0,7,0,4,2] [] Required := by
  refine priced 10000 [(517,p 0x193149325a0e4c831439881cc3162882),(604,p 0xc98a493250722398a18c4162882),(86,p 0x64a52499283911cc5122082),(86,p 0x64a524992838f18c5122082)] ?_
  decide +kernel

theorem step141571 : Forces 13 101 11 [1,0,8,0,5,9,3,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step383355 : Forces 13 101 14 [1,10,8,0,5,9,3,0,7,0,4,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step383356 : Forces 13 101 14 [1,10,8,13,5,9,3,0,7,0,4,2] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step383357 : Forces 13 101 14 [1,10,8,0,5,9,3,13,7,0,4,2] [] Required := by
  refine priced 25 [(1,p 0x64c5246290314718a30b51499041872083902),(2,p 0x192949162106)] ?_
  decide +kernel

theorem step383358 : Forces 13 101 14 [1,10,8,0,5,9,3,0,7,13,4,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step312437 : Forces 13 101 13 [1,10,8,0,5,9,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step383355 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step383356⟩, True.intro⟩, True.intro⟩, True.intro⟩, step383357⟩, True.intro⟩, step383358⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step219384 : Forces 13 101 12 [1,10,8,0,5,9,3,0,7,0,4,2] [] Required := by
  refine advance 5 7 ?_ step312437
  decide +kernel

theorem step141572 : Forces 13 101 11 [1,10,8,0,5,9,3,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step219384
  decide +kernel

theorem step141573 : Forces 13 101 11 [1,0,8,10,5,9,3,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step141574 : Forces 13 101 11 [1,0,8,0,5,9,3,10,7,0,4,2] [] Required := by
  refine collision 4 7 7 9 17 ?_
  decide +kernel

theorem step141575 : Forces 13 101 11 [1,0,8,0,5,9,3,0,7,10,4,2] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step80982 : Forces 13 101 10 [1,0,8,0,5,9,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step141571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141572⟩, True.intro⟩, step141573⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141574⟩, True.intro⟩, step141575⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80983 : Forces 13 101 10 [1,0,8,0,5,0,3,9,7,0,4,2] [] Required := by
  refine priced 9998 [(625,p 0x19314918a40c51c99262911c83162882),(208,p 0x19314918a40c51c992628d1483162882),(1667,p 0xa1082)] ?_
  decide +kernel

theorem step80984 : Forces 13 101 10 [1,0,8,0,5,0,3,0,7,9,4,2] [] Required := by
  refine priced 10 [(1,p 0x4c941c88e628b1483122082),(1,p 0x4c941c88e628b14830e1882)] ?_
  decide +kernel

theorem step38647 : Forces 13 101 9 [1,0,8,0,5,0,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step80979 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80980⟩, True.intro⟩, step80981⟩, True.intro⟩, step80982⟩, True.intro⟩, step80983⟩, True.intro⟩, step80984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80985 : Forces 13 101 10 [1,0,0,8,5,0,3,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step219385 : Forces 13 101 12 [1,9,0,8,5,0,3,0,7,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step219386 : Forces 13 101 12 [1,9,11,8,5,0,3,0,7,0,4,2] [] Required := by
  refine priced 9997 [(235,p 0x32629264c41c99262883103986),(118,p 0x32629264c41c99062873103186),(823,p 0x1931492a4a0e4473143988)] ?_
  decide +kernel

theorem step219387 : Forces 13 101 12 [1,9,0,8,5,11,3,0,7,0,4,2] [] Required := by
  refine priced 9997 [(185,p 0xc98a499310712830941442083c518828c2),(741,p 0x64c5249928388418420a2c418820c2),(555,p 0x3262924c941c420c2c318818c2)] ?_
  decide +kernel

theorem step219388 : Forces 13 101 12 [1,9,0,8,5,0,3,11,7,0,4,2] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e4c931441883c518828c2),(416,p 0xc98a48c520628e4c8314418834518828c2),(1250,p 0x18c6)] ?_
  decide +kernel

theorem step312438 : Forces 13 101 13 [1,9,0,8,5,0,3,0,7,11,4,2] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step312439 : Forces 13 101 13 [1,9,12,8,5,0,3,0,7,11,4,2] [] Required := by
  refine collision 0 3 8 11 22 ?_
  decide +kernel

theorem step312440 : Forces 13 101 13 [1,9,0,8,5,12,3,0,7,11,4,2] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step312441 : Forces 13 101 13 [1,9,0,8,5,0,3,12,7,11,4,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step219389 : Forces 13 101 12 [1,9,0,8,5,0,3,0,7,11,4,2] [] Required := by
  refine splitGap ?_ step312438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312439⟩, True.intro⟩, True.intro⟩, step312440⟩, True.intro⟩, step312441⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141576 : Forces 13 101 11 [1,9,0,8,5,0,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step219385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step219386⟩, True.intro⟩, True.intro⟩, step219387⟩, True.intro⟩, step219388⟩, True.intro⟩, step219389⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80986 : Forces 13 101 10 [1,9,0,8,5,0,3,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step141576
  decide +kernel

theorem step80987 : Forces 13 101 10 [1,0,9,8,5,0,3,0,7,0,4,2] [] Required := by
  refine priced 10000 [(517,p 0x193149325a0e4c831439881cc3162882),(604,p 0xc98a493250722398a18c4162882),(86,p 0x64a52499283911cc5122082),(86,p 0x64a524992838f18c5122082)] ?_
  decide +kernel

theorem step80988 : Forces 13 101 10 [1,0,0,8,5,9,3,0,7,0,4,2] [] Required := by
  refine priced 9998 [(208,p 0x19314932620e310614828941079e3882),(417,p 0xc98a49525071283084146922082),(625,p 0x64c524990838841848e1882),(1042,p 0x38a1082)] ?_
  decide +kernel

theorem step80989 : Forces 13 101 10 [1,0,0,8,5,0,3,9,7,0,4,2] [] Required := by
  refine priced 9998 [(556,p 0x19314918a40c51c99262883107962882),(277,p 0x19314918a40c51c99062883105962882),(1389,p 0x38a1082)] ?_
  decide +kernel

theorem step80990 : Forces 13 101 10 [1,0,0,8,5,0,3,0,7,9,4,2] [] Required := by
  refine collision 3 5 9 11 13 ?_
  decide +kernel

theorem step38648 : Forces 13 101 9 [1,0,0,8,5,0,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step80985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80986⟩, step80987⟩, True.intro⟩, True.intro⟩, step80988⟩, True.intro⟩, step80989⟩, True.intro⟩, step80990⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80991 : Forces 13 101 10 [1,0,0,0,5,8,3,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c21051e5962882),(1,p 0x193149264a0e21061a4922082),(1,p 0x18a51321071638e1882)] ?_
  decide +kernel

theorem step312442 : Forces 13 101 13 [1,9,0,0,5,8,3,0,7,0,4,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step421689 : Forces 13 101 15 [1,9,12,0,5,8,3,0,7,0,4,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step421690 : Forces 13 101 15 [1,9,12,14,5,8,3,0,7,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a),(834,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step421691 : Forces 13 101 15 [1,9,12,0,5,8,3,14,7,0,4,2] [] Required := by
  refine collision 1 3 7 9 21 ?_
  decide +kernel

theorem step421692 : Forces 13 101 15 [1,9,12,0,5,8,3,0,7,14,4,2] [] Required := by
  refine collision 1 3 8 10 21 ?_
  decide +kernel

theorem step383359 : Forces 13 101 14 [1,9,12,0,5,8,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step421689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step421690⟩, True.intro⟩, True.intro⟩, True.intro⟩, step421691⟩, True.intro⟩, step421692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step312443 : Forces 13 101 13 [1,9,12,0,5,8,3,0,7,0,4,2] [] Required := by
  refine advance 4 6 ?_ step383359
  decide +kernel

theorem step312444 : Forces 13 101 13 [1,9,0,12,5,8,3,0,7,0,4,2] [] Required := by
  refine priced 10002 [(833,p 0x64c5249928389418420a2c418820c2),(834,p 0x3262924c941c420c2c318818c2)] ?_
  decide +kernel

theorem step312445 : Forces 13 101 13 [1,9,0,0,5,8,3,12,7,0,4,2] [] Required := by
  refine priced 11 [(1,p 0x19314914a40f24418820c2),(1,p 0xc94a48b1c318818c2),(2,p 0x1218c6)] ?_
  decide +kernel

theorem step312446 : Forces 13 101 13 [1,9,0,0,5,8,3,0,7,12,4,2] [] Required := by
  refine collision 4 7 9 11 16 ?_
  decide +kernel

theorem step219390 : Forces 13 101 12 [1,9,0,0,5,8,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step312442 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step312443⟩, step312444⟩, True.intro⟩, True.intro⟩, True.intro⟩, step312445⟩, True.intro⟩, step312446⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step141577 : Forces 13 101 11 [1,9,0,0,5,8,3,0,7,0,4,2] [] Required := by
  refine advance 5 7 ?_ step219390
  decide +kernel

theorem step80992 : Forces 13 101 10 [1,9,0,0,5,8,3,0,7,0,4,2] [] Required := by
  refine advance 0 2 ?_ step141577
  decide +kernel

theorem step141578 : Forces 13 101 11 [1,0,9,0,5,8,3,0,7,0,4,2] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f1483162882),(1,p 0xc98a493250710830d1083122082),(1,p 0x314a26420e14840e1882)] ?_
  decide +kernel

theorem step141579 : Forces 13 101 11 [1,10,9,0,5,8,3,0,7,0,4,2] [] Required := by
  refine collision 0 2 5 7 11 ?_
  decide +kernel

theorem step141580 : Forces 13 101 11 [1,0,9,10,5,8,3,0,7,0,4,2] [] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c2105162882),(1,p 0x193149264a0e2106122082),(1,p 0x18a51321070e1882)] ?_
  decide +kernel

theorem step141581 : Forces 13 101 11 [1,0,9,0,5,8,3,10,7,0,4,2] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step141582 : Forces 13 101 11 [1,0,9,0,5,8,3,0,7,10,4,2] [] Required := by
  refine collision 4 7 9 12 16 ?_
  decide +kernel

theorem step80993 : Forces 13 101 10 [1,0,9,0,5,8,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step141578 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step141579⟩, True.intro⟩, step141580⟩, True.intro⟩, True.intro⟩, True.intro⟩, step141581⟩, True.intro⟩, step141582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step80994 : Forces 13 101 10 [1,0,0,9,5,8,3,0,7,0,4,2] [] Required := by
  refine priced 40 [(1,p 0x19314932620e310614828941079e3882),(4,p 0x64c52499283884184922082)] ?_
  decide +kernel

theorem step80995 : Forces 13 101 10 [1,0,0,0,5,8,3,9,7,0,4,2] [] Required := by
  refine collision 4 7 7 9 16 ?_
  decide +kernel

theorem step80996 : Forces 13 101 10 [1,0,0,0,5,8,3,0,7,9,4,2] [] Required := by
  refine collision 4 6 9 11 13 ?_
  decide +kernel

theorem step38649 : Forces 13 101 9 [1,0,0,0,5,8,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step80991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step80992⟩, step80993⟩, step80994⟩, True.intro⟩, True.intro⟩, True.intro⟩, step80995⟩, True.intro⟩, step80996⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38650 : Forces 13 101 9 [1,0,0,0,5,0,3,8,7,0,4,2] [] Required := by
  refine priced 9997 [(98,p 0x326292314818a39930c52689e3882),(686,p 0x326292314818a39324c51e6962882),(1569,p 0x38a1082)] ?_
  decide +kernel

theorem step38651 : Forces 13 101 9 [1,0,0,0,5,0,3,0,7,8,4,2] [] Required := by
  refine priced 10004 [(313,p 0xc98839120c51e5962882),(625,p 0x992838f1cc51e58e1882),(312,p 0x992838f1cc51658e1882),(625,p 0x992838f1cc51648e1882)] ?_
  decide +kernel

theorem step17368 : Forces 13 101 8 [1,0,0,0,5,0,3,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step38645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38646⟩, step38647⟩, step38648⟩, True.intro⟩, step38649⟩, True.intro⟩, step38650⟩, True.intro⟩, step38651⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
