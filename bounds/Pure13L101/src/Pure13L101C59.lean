import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22823 : Forces 13 101 9 [1,2,0,0,6,0,0,7,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x659312826990628f2c518828c2),(1,p 0x65925282688e628d24418820c2),(1,p 0x65325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step22824 : Forces 13 101 9 [1,2,8,0,6,0,0,7,0,0,4,5] [] Required := by
  refine priced 10000 [(455,p 0x32c96941344831468a41852082902),(454,p 0x32b94941344831468a41852082902),(1818,p 0x2e99294113463142108)] ?_
  decide +kernel

theorem step101588 : Forces 13 101 11 [1,2,0,8,6,0,0,7,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c9894134c831439882c518828c2),(1,p 0x32c929413447314318824418820c2),(1,p 0x194c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step101589 : Forces 13 101 11 [1,2,10,8,6,0,0,7,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x32c9894134c83143988),(1,p 0x32c9294134473143188),(1,p 0x194c94a089e318a)] ?_
  decide +kernel

theorem step166946 : Forces 13 101 12 [1,2,0,8,6,10,0,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step166947 : Forces 13 101 12 [1,2,11,8,6,10,0,7,0,0,4,5] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step166948 : Forces 13 101 12 [1,2,0,8,6,10,11,7,0,0,4,5] [] Required := by
  refine priced 9997 [(417,p 0x65931281693894984a4a34618830c2),(416,p 0x32c98940a49c4a4c34618830c2)] ?_
  decide +kernel

theorem step166949 : Forces 13 101 12 [1,2,0,8,6,10,0,7,11,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step254065 : Forces 13 101 13 [1,2,0,8,6,10,0,7,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step254066 : Forces 13 101 13 [1,2,12,8,6,10,0,7,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step349616 : Forces 13 101 14 [1,2,0,8,6,10,12,7,0,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step349617 : Forces 13 101 14 [1,2,13,8,6,10,12,7,0,11,4,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step349618 : Forces 13 101 14 [1,2,0,8,6,10,12,7,13,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step254067 : Forces 13 101 13 [1,2,0,8,6,10,12,7,0,11,4,5] [] Required := by
  refine splitGap ?_ step349616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349617⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349618⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349619 : Forces 13 101 14 [1,2,0,8,6,10,0,7,12,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step349620 : Forces 13 101 14 [1,2,13,8,6,10,0,7,12,11,4,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step349621 : Forces 13 101 14 [1,2,0,8,6,10,13,7,12,11,4,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step254068 : Forces 13 101 13 [1,2,0,8,6,10,0,7,12,11,4,5] [] Required := by
  refine splitGap ?_ step349619 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349620⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349621⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166950 : Forces 13 101 12 [1,2,0,8,6,10,0,7,0,11,4,5] [] Required := by
  refine splitGap ?_ step254065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254066⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254067⟩, True.intro⟩, step254068⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101590 : Forces 13 101 11 [1,2,0,8,6,10,0,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step166946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166948⟩, True.intro⟩, step166949⟩, step166950⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166951 : Forces 13 101 12 [1,2,0,8,6,0,10,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step166952 : Forces 13 101 12 [1,2,11,8,6,0,10,7,0,0,4,5] [] Required := by
  refine collision 0 3 3 5 14 ?_
  decide +kernel

theorem step166953 : Forces 13 101 12 [1,2,0,8,6,11,10,7,0,0,4,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step166954 : Forces 13 101 12 [1,2,0,8,6,0,10,7,11,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x64c52462904c831439882c518828c2)] ?_
  decide +kernel

theorem step254069 : Forces 13 101 13 [1,2,0,8,6,0,10,7,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step254070 : Forces 13 101 13 [1,2,12,8,6,0,10,7,0,11,4,5] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step349622 : Forces 13 101 14 [1,2,0,8,6,12,10,7,0,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step349623 : Forces 13 101 14 [1,2,13,8,6,12,10,7,0,11,4,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step349624 : Forces 13 101 14 [1,2,0,8,6,12,10,7,13,11,4,5] [] Required := by
  refine collision 7 9 9 12 20 ?_
  decide +kernel

theorem step254071 : Forces 13 101 13 [1,2,0,8,6,12,10,7,0,11,4,5] [] Required := by
  refine splitGap ?_ step349622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349623⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254072 : Forces 13 101 13 [1,2,0,8,6,0,10,7,12,11,4,5] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step166955 : Forces 13 101 12 [1,2,0,8,6,0,10,7,0,11,4,5] [] Required := by
  refine splitGap ?_ step254069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254070⟩, True.intro⟩, True.intro⟩, step254071⟩, True.intro⟩, True.intro⟩, step254072⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101591 : Forces 13 101 11 [1,2,0,8,6,0,10,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step166951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166952⟩, True.intro⟩, True.intro⟩, step166953⟩, True.intro⟩, True.intro⟩, step166954⟩, step166955⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101592 : Forces 13 101 11 [1,2,0,8,6,0,0,7,10,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step101593 : Forces 13 101 11 [1,2,0,8,6,0,0,7,0,10,4,5] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step51263 : Forces 13 101 10 [1,2,0,8,6,0,0,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step101588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101589⟩, True.intro⟩, True.intro⟩, step101590⟩, step101591⟩, True.intro⟩, step101592⟩, step101593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22825 : Forces 13 101 9 [1,2,0,8,6,0,0,7,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51263
  decide +kernel

theorem step101594 : Forces 13 101 11 [1,2,0,0,6,8,0,7,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step101595 : Forces 13 101 11 [1,2,10,0,6,8,0,7,0,0,4,5] [] Required := by
  refine priced 1 [(1,p 0xa92948739c2108)] ?_
  decide +kernel

theorem step166956 : Forces 13 101 12 [1,2,0,10,6,8,0,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step166957 : Forces 13 101 12 [1,2,11,10,6,8,0,7,0,0,4,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step254073 : Forces 13 101 13 [1,2,0,10,6,8,11,7,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step254074 : Forces 13 101 13 [1,2,12,10,6,8,11,7,0,0,4,5] [] Required := by
  refine collision 0 4 4 7 25 ?_
  decide +kernel

theorem step254075 : Forces 13 101 13 [1,2,0,10,6,8,11,7,12,0,4,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step254076 : Forces 13 101 13 [1,2,0,10,6,8,11,7,0,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step166958 : Forces 13 101 12 [1,2,0,10,6,8,11,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step254073 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254075⟩, step254076⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254077 : Forces 13 101 13 [1,2,0,10,6,8,0,7,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step254078 : Forces 13 101 13 [1,2,12,10,6,8,0,7,11,0,4,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step254079 : Forces 13 101 13 [1,2,0,10,6,8,12,7,11,0,4,5] [] Required := by
  refine priced 33 [(2,p 0xc98a48c5205a8e34618830c2),(1,p 0xc98a48c5205a8e2c518828c2)] ?_
  decide +kernel

theorem step254080 : Forces 13 101 13 [1,2,0,10,6,8,0,7,11,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step166959 : Forces 13 101 12 [1,2,0,10,6,8,0,7,11,0,4,5] [] Required := by
  refine splitGap ?_ step254077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254078⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254079⟩, True.intro⟩, True.intro⟩, step254080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254081 : Forces 13 101 13 [1,2,0,10,6,8,0,7,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step254082 : Forces 13 101 13 [1,2,12,10,6,8,0,7,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step254083 : Forces 13 101 13 [1,2,0,10,6,8,12,7,0,11,4,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step349625 : Forces 13 101 14 [1,2,0,10,6,8,0,7,12,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step349626 : Forces 13 101 14 [1,2,13,10,6,8,0,7,12,11,4,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step349627 : Forces 13 101 14 [1,2,0,10,6,8,13,7,12,11,4,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step254084 : Forces 13 101 13 [1,2,0,10,6,8,0,7,12,11,4,5] [] Required := by
  refine splitGap ?_ step349625 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349626⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349627⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166960 : Forces 13 101 12 [1,2,0,10,6,8,0,7,0,11,4,5] [] Required := by
  refine splitGap ?_ step254081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254082⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254083⟩, True.intro⟩, step254084⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101596 : Forces 13 101 11 [1,2,0,10,6,8,0,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step166956 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166957⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166958⟩, True.intro⟩, step166959⟩, step166960⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166961 : Forces 13 101 12 [1,2,0,0,6,8,10,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step166962 : Forces 13 101 12 [1,2,11,0,6,8,10,7,0,0,4,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step166963 : Forces 13 101 12 [1,2,0,11,6,8,10,7,0,0,4,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step166964 : Forces 13 101 12 [1,2,0,0,6,8,10,7,11,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step254085 : Forces 13 101 13 [1,2,0,0,6,8,10,7,0,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step254086 : Forces 13 101 13 [1,2,12,0,6,8,10,7,0,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step254087 : Forces 13 101 13 [1,2,0,12,6,8,10,7,0,11,4,5] [] Required := by
  refine collision 3 5 5 7 18 ?_
  decide +kernel

theorem step349628 : Forces 13 101 14 [1,2,0,0,6,8,10,7,12,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0xf2c518828c2),(1,p 0xd24418820c2),(1,p 0xb1c318818c2)] ?_
  decide +kernel

theorem step349629 : Forces 13 101 14 [1,2,13,0,6,8,10,7,12,11,4,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step349630 : Forces 13 101 14 [1,2,0,13,6,8,10,7,12,11,4,5] [] Required := by
  refine collision 3 6 8 11 27 ?_
  decide +kernel

theorem step254088 : Forces 13 101 13 [1,2,0,0,6,8,10,7,12,11,4,5] [] Required := by
  refine splitGap ?_ step349628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349629⟩, step349630⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166965 : Forces 13 101 12 [1,2,0,0,6,8,10,7,0,11,4,5] [] Required := by
  refine splitGap ?_ step254085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254086⟩, step254087⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254088⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101597 : Forces 13 101 11 [1,2,0,0,6,8,10,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step166961 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166962⟩, step166963⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166964⟩, step166965⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166966 : Forces 13 101 12 [1,2,0,0,6,8,0,7,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step166967 : Forces 13 101 12 [1,2,11,0,6,8,0,7,10,0,4,5] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step166968 : Forces 13 101 12 [1,2,0,11,6,8,0,7,10,0,4,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step254089 : Forces 13 101 13 [1,2,0,0,6,8,11,7,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step254090 : Forces 13 101 13 [1,2,12,0,6,8,11,7,10,0,4,5] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step254091 : Forces 13 101 13 [1,2,0,12,6,8,11,7,10,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step254092 : Forces 13 101 13 [1,2,0,0,6,8,11,7,10,12,4,5] [] Required := by
  refine collision 5 8 8 11 26 ?_
  decide +kernel

theorem step166969 : Forces 13 101 12 [1,2,0,0,6,8,11,7,10,0,4,5] [] Required := by
  refine splitGap ?_ step254089 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254090⟩, step254091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254092⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254093 : Forces 13 101 13 [1,2,0,0,6,8,0,7,10,11,4,5] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step254094 : Forces 13 101 13 [1,2,12,0,6,8,0,7,10,11,4,5] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step349631 : Forces 13 101 14 [1,2,0,12,6,8,0,7,10,11,4,5] [13] Required := by
  refine priced 18 [(1,p 0x992730839439c82c518828c2),(1,p 0x4c839839ca24418820c2),(1,p 0x2239cc1c318818c2)] ?_
  decide +kernel

theorem step349632 : Forces 13 101 14 [1,2,13,12,6,8,0,7,10,11,4,5] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step349633 : Forces 13 101 14 [1,2,0,12,6,8,13,7,10,11,4,5] [] Required := by
  refine collision 6 8 9 12 20 ?_
  decide +kernel

theorem step254095 : Forces 13 101 13 [1,2,0,12,6,8,0,7,10,11,4,5] [] Required := by
  refine splitGap ?_ step349631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349632⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349633⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254096 : Forces 13 101 13 [1,2,0,0,6,8,12,7,10,11,4,5] [] Required := by
  refine collision 5 7 9 12 20 ?_
  decide +kernel

theorem step166970 : Forces 13 101 12 [1,2,0,0,6,8,0,7,10,11,4,5] [] Required := by
  refine splitGap ?_ step254093 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254094⟩, step254095⟩, True.intro⟩, True.intro⟩, step254096⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101598 : Forces 13 101 11 [1,2,0,0,6,8,0,7,10,0,4,5] [] Required := by
  refine splitGap ?_ step166966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166967⟩, step166968⟩, True.intro⟩, True.intro⟩, step166969⟩, True.intro⟩, True.intro⟩, step166970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101599 : Forces 13 101 11 [1,2,0,0,6,8,0,7,0,10,4,5] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step51264 : Forces 13 101 10 [1,2,0,0,6,8,0,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step101594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101595⟩, step101596⟩, True.intro⟩, True.intro⟩, step101597⟩, True.intro⟩, step101598⟩, step101599⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22826 : Forces 13 101 9 [1,2,0,0,6,8,0,7,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51264
  decide +kernel

theorem step101600 : Forces 13 101 11 [1,2,0,0,6,0,8,7,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step101601 : Forces 13 101 11 [1,2,10,0,6,0,8,7,0,0,4,5] [] Required := by
  refine priced 1 [(1,p 0xa9294863182108)] ?_
  decide +kernel

theorem step166971 : Forces 13 101 12 [1,2,0,10,6,0,8,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step166972 : Forces 13 101 12 [1,2,11,10,6,0,8,7,0,0,4,5] [] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step254097 : Forces 13 101 13 [1,2,0,10,6,11,8,7,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step254098 : Forces 13 101 13 [1,2,12,10,6,11,8,7,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step254099 : Forces 13 101 13 [1,2,0,10,6,11,8,7,12,0,4,5] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step254100 : Forces 13 101 13 [1,2,0,10,6,11,8,7,0,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step166973 : Forces 13 101 12 [1,2,0,10,6,11,8,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step254097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254098⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254099⟩, step254100⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254101 : Forces 13 101 13 [1,2,0,10,6,0,8,7,11,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step254102 : Forces 13 101 13 [1,2,12,10,6,0,8,7,11,0,4,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step254103 : Forces 13 101 13 [1,2,0,10,6,12,8,7,11,0,4,5] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step254104 : Forces 13 101 13 [1,2,0,10,6,0,8,7,11,12,4,5] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step166974 : Forces 13 101 12 [1,2,0,10,6,0,8,7,11,0,4,5] [] Required := by
  refine splitGap ?_ step254101 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254102⟩, True.intro⟩, True.intro⟩, step254103⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254104⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166975 : Forces 13 101 12 [1,2,0,10,6,0,8,7,0,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step101602 : Forces 13 101 11 [1,2,0,10,6,0,8,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step166971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166972⟩, True.intro⟩, True.intro⟩, step166973⟩, True.intro⟩, True.intro⟩, step166974⟩, step166975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166976 : Forces 13 101 12 [1,2,0,0,6,10,8,7,0,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step166977 : Forces 13 101 12 [1,2,11,0,6,10,8,7,0,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x5494a42108)] ?_
  decide +kernel

theorem step254105 : Forces 13 101 13 [1,2,0,11,6,10,8,7,0,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step254106 : Forces 13 101 13 [1,2,12,11,6,10,8,7,0,0,4,5] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step254107 : Forces 13 101 13 [1,2,0,11,6,10,8,7,12,0,4,5] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step254108 : Forces 13 101 13 [1,2,0,11,6,10,8,7,0,12,4,5] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step166978 : Forces 13 101 12 [1,2,0,11,6,10,8,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step254105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254106⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254107⟩, step254108⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166979 : Forces 13 101 12 [1,2,0,0,6,10,8,7,11,0,4,5] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step166980 : Forces 13 101 12 [1,2,0,0,6,10,8,7,0,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step101603 : Forces 13 101 11 [1,2,0,0,6,10,8,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step166976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166977⟩, step166978⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166979⟩, step166980⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166981 : Forces 13 101 12 [1,2,0,0,6,0,8,7,10,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step254109 : Forces 13 101 13 [1,2,11,0,6,0,8,7,10,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step254110 : Forces 13 101 13 [1,2,11,12,6,0,8,7,10,0,4,5] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step254111 : Forces 13 101 13 [1,2,11,0,6,12,8,7,10,0,4,5] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step254112 : Forces 13 101 13 [1,2,11,0,6,0,8,7,10,12,4,5] [] Required := by
  refine priced 1 [(1,p 0x63182108)] ?_
  decide +kernel

theorem step166982 : Forces 13 101 12 [1,2,11,0,6,0,8,7,10,0,4,5] [] Required := by
  refine splitGap ?_ step254109 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step254110⟩, True.intro⟩, step254111⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254112⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166983 : Forces 13 101 12 [1,2,0,11,6,0,8,7,10,0,4,5] [] Required := by
  refine collision 3 5 7 9 17 ?_
  decide +kernel

theorem step166984 : Forces 13 101 12 [1,2,0,0,6,11,8,7,10,0,4,5] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step166985 : Forces 13 101 12 [1,2,0,0,6,0,8,7,10,11,4,5] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step101604 : Forces 13 101 11 [1,2,0,0,6,0,8,7,10,0,4,5] [] Required := by
  refine splitGap ?_ step166981 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166982⟩, step166983⟩, True.intro⟩, step166984⟩, True.intro⟩, True.intro⟩, True.intro⟩, step166985⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166986 : Forces 13 101 12 [1,2,0,0,6,0,8,7,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step166987 : Forces 13 101 12 [1,2,11,0,6,0,8,7,0,10,4,5] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step254113 : Forces 13 101 13 [1,2,0,11,6,0,8,7,0,10,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step254114 : Forces 13 101 13 [1,2,12,11,6,0,8,7,0,10,4,5] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step349634 : Forces 13 101 14 [1,2,0,11,6,12,8,7,0,10,4,5] [13] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step349635 : Forces 13 101 14 [1,2,13,11,6,12,8,7,0,10,4,5] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step349636 : Forces 13 101 14 [1,2,0,11,6,12,8,7,13,10,4,5] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step254115 : Forces 13 101 13 [1,2,0,11,6,12,8,7,0,10,4,5] [] Required := by
  refine splitGap ?_ step349634 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349635⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349636⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step254116 : Forces 13 101 13 [1,2,0,11,6,0,8,7,12,10,4,5] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step166988 : Forces 13 101 12 [1,2,0,11,6,0,8,7,0,10,4,5] [] Required := by
  refine splitGap ?_ step254113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254114⟩, True.intro⟩, True.intro⟩, step254115⟩, True.intro⟩, True.intro⟩, step254116⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166989 : Forces 13 101 12 [1,2,0,0,6,11,8,7,0,10,4,5] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step166990 : Forces 13 101 12 [1,2,0,0,6,0,8,7,11,10,4,5] [] Required := by
  refine priced 9999 [(833,p 0x990628f2c518828c2),(834,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step101605 : Forces 13 101 11 [1,2,0,0,6,0,8,7,0,10,4,5] [] Required := by
  refine splitGap ?_ step166986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166987⟩, step166988⟩, True.intro⟩, step166989⟩, True.intro⟩, True.intro⟩, step166990⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step51265 : Forces 13 101 10 [1,2,0,0,6,0,8,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step101600 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101601⟩, step101602⟩, True.intro⟩, step101603⟩, True.intro⟩, True.intro⟩, step101604⟩, step101605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22827 : Forces 13 101 9 [1,2,0,0,6,0,8,7,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51265
  decide +kernel

theorem step101606 : Forces 13 101 11 [1,2,0,0,6,0,0,7,8,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step101607 : Forces 13 101 11 [1,2,10,0,6,0,0,7,8,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831468a41852082902),(1,p 0x1e318c)] ?_
  decide +kernel

theorem step101608 : Forces 13 101 11 [1,2,0,10,6,0,0,7,8,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step166991 : Forces 13 101 12 [1,2,0,0,6,10,0,7,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step166992 : Forces 13 101 12 [1,2,11,0,6,10,0,7,8,0,4,5] [] Required := by
  refine priced 1 [(1,p 0x14a50739c2108)] ?_
  decide +kernel

theorem step166993 : Forces 13 101 12 [1,2,0,11,6,10,0,7,8,0,4,5] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step254117 : Forces 13 101 13 [1,2,0,0,6,10,11,7,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step254118 : Forces 13 101 13 [1,2,12,0,6,10,11,7,8,0,4,5] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step254119 : Forces 13 101 13 [1,2,0,12,6,10,11,7,8,0,4,5] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step254120 : Forces 13 101 13 [1,2,0,0,6,10,11,7,8,12,4,5] [] Required := by
  refine collision 5 7 9 12 21 ?_
  decide +kernel

theorem step166994 : Forces 13 101 12 [1,2,0,0,6,10,11,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step254117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step254118⟩, step254119⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254120⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166995 : Forces 13 101 12 [1,2,0,0,6,10,0,7,8,11,4,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step101609 : Forces 13 101 11 [1,2,0,0,6,10,0,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step166991 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166992⟩, step166993⟩, True.intro⟩, True.intro⟩, step166994⟩, True.intro⟩, True.intro⟩, step166995⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166996 : Forces 13 101 12 [1,2,0,0,6,0,10,7,8,0,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step254121 : Forces 13 101 13 [1,2,11,0,6,0,10,7,8,0,4,5] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step254122 : Forces 13 101 13 [1,2,11,12,6,0,10,7,8,0,4,5] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step254123 : Forces 13 101 13 [1,2,11,0,6,12,10,7,8,0,4,5] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step254124 : Forces 13 101 13 [1,2,11,0,6,0,10,7,8,12,4,5] [] Required := by
  refine priced 18 [(1,p 0x4c831478a41852082902),(1,p 0x44731468841842082102),(1,p 0x3c63142908)] ?_
  decide +kernel

theorem step166997 : Forces 13 101 12 [1,2,11,0,6,0,10,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step254121 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step254122⟩, True.intro⟩, step254123⟩, True.intro⟩, True.intro⟩, True.intro⟩, step254124⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step166998 : Forces 13 101 12 [1,2,0,11,6,0,10,7,8,0,4,5] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step166999 : Forces 13 101 12 [1,2,0,0,6,11,10,7,8,0,4,5] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step167000 : Forces 13 101 12 [1,2,0,0,6,0,10,7,8,11,4,5] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step101610 : Forces 13 101 11 [1,2,0,0,6,0,10,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step166996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step166997⟩, step166998⟩, True.intro⟩, step166999⟩, True.intro⟩, True.intro⟩, True.intro⟩, step167000⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101611 : Forces 13 101 11 [1,2,0,0,6,0,0,7,8,10,4,5] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step51266 : Forces 13 101 10 [1,2,0,0,6,0,0,7,8,0,4,5] [] Required := by
  refine splitGap ?_ step101606 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101607⟩, step101608⟩, True.intro⟩, step101609⟩, step101610⟩, True.intro⟩, True.intro⟩, step101611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22828 : Forces 13 101 9 [1,2,0,0,6,0,0,7,8,0,4,5] [] Required := by
  refine advance 10 12 ?_ step51266
  decide +kernel

theorem step101612 : Forces 13 101 11 [1,2,0,0,6,0,0,7,0,8,4,5] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f2c518828c2),(1,p 0x1925282688e628d24418820c2),(1,p 0x1325282278c628b1c318818c2)] ?_
  decide +kernel

theorem step101613 : Forces 13 101 11 [1,2,10,0,6,0,0,7,0,8,4,5] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step167001 : Forces 13 101 12 [1,2,0,10,6,0,0,7,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step167002 : Forces 13 101 12 [1,2,11,10,6,0,0,7,0,8,4,5] [] Required := by
  refine priced 18 [(1,p 0xc9894134c83143988),(1,p 0xc9294134473143188),(1,p 0x4c94a089e318a)] ?_
  decide +kernel

theorem step167003 : Forces 13 101 12 [1,2,0,10,6,11,0,7,0,8,4,5] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step349637 : Forces 13 101 14 [1,2,0,10,6,0,11,7,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step349638 : Forces 13 101 14 [1,2,13,10,6,0,11,7,0,8,4,5] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step404210 : Forces 13 101 15 [1,2,0,10,6,13,11,7,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404211 : Forces 13 101 15 [1,2,14,10,6,13,11,7,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404212 : Forces 13 101 15 [1,2,0,10,6,13,11,7,14,8,4,5] [] Required := by
  refine collision 5 8 8 12 31 ?_
  decide +kernel

theorem step349639 : Forces 13 101 14 [1,2,0,10,6,13,11,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step404210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404211⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404212⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349640 : Forces 13 101 14 [1,2,0,10,6,0,11,7,13,8,4,5] [] Required := by
  refine priced 9 [(1,p 0x4c831439882c518828c2)] ?_
  decide +kernel

theorem step254125 : Forces 13 101 13 [1,2,0,10,6,0,11,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step349637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349638⟩, True.intro⟩, True.intro⟩, step349639⟩, True.intro⟩, True.intro⟩, step349640⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167004 : Forces 13 101 12 [1,2,0,10,6,0,11,7,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step254125
  decide +kernel

theorem step167005 : Forces 13 101 12 [1,2,0,10,6,0,0,7,11,8,4,5] [] Required := by
  refine priced 9 [(1,p 0x1344731431882c518828c2),(3,p 0x1e318c)] ?_
  decide +kernel

theorem step101614 : Forces 13 101 11 [1,2,0,10,6,0,0,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step167001 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167002⟩, True.intro⟩, True.intro⟩, step167003⟩, step167004⟩, True.intro⟩, step167005⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167006 : Forces 13 101 12 [1,2,0,0,6,10,0,7,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step167007 : Forces 13 101 12 [1,2,11,0,6,10,0,7,0,8,4,5] [] Required := by
  refine priced 10000 [(769,p 0x64c4a0990730839468a41852082902),(1539,p 0x264a504473982908)] ?_
  decide +kernel

theorem step167008 : Forces 13 101 12 [1,2,0,11,6,10,0,7,0,8,4,5] [] Required := by
  refine collision 3 5 9 12 17 ?_
  decide +kernel

theorem step349641 : Forces 13 101 14 [1,2,0,0,6,10,11,7,0,8,4,5] [13] Required := by
  refine priced 18 [(1,p 0x326250252712930f2c518828c2),(1,p 0x19252812938d24418820c2),(1,p 0x992940b1c318818c2)] ?_
  decide +kernel

theorem step349642 : Forces 13 101 14 [1,2,13,0,6,10,11,7,0,8,4,5] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step404213 : Forces 13 101 15 [1,2,0,13,6,10,11,7,0,8,4,5] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step404214 : Forces 13 101 15 [1,2,14,13,6,10,11,7,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step404215 : Forces 13 101 15 [1,2,0,13,6,10,11,7,14,8,4,5] [] Required := by
  refine collision 3 6 7 10 29 ?_
  decide +kernel

theorem step349643 : Forces 13 101 14 [1,2,0,13,6,10,11,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step404213 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404214⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404215⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step349644 : Forces 13 101 14 [1,2,0,0,6,10,11,7,13,8,4,5] [] Required := by
  refine collision 5 7 8 10 21 ?_
  decide +kernel

theorem step254126 : Forces 13 101 13 [1,2,0,0,6,10,11,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step349641 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349642⟩, step349643⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349644⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step167009 : Forces 13 101 12 [1,2,0,0,6,10,11,7,0,8,4,5] [] Required := by
  refine advance 9 11 ?_ step254126
  decide +kernel

theorem step167010 : Forces 13 101 12 [1,2,0,0,6,10,0,7,11,8,4,5] [] Required := by
  refine priced 10000 [(3333,p 0x88e730b1c318818c2),(3334,p 0x2108)] ?_
  decide +kernel

theorem step101615 : Forces 13 101 11 [1,2,0,0,6,10,0,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step167006 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step167007⟩, step167008⟩, True.intro⟩, True.intro⟩, step167009⟩, True.intro⟩, step167010⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step101616 : Forces 13 101 11 [1,2,0,0,6,0,10,7,0,8,4,5] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step101617 : Forces 13 101 11 [1,2,0,0,6,0,0,7,10,8,4,5] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step51267 : Forces 13 101 10 [1,2,0,0,6,0,0,7,0,8,4,5] [] Required := by
  refine splitGap ?_ step101612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step101613⟩, step101614⟩, True.intro⟩, step101615⟩, step101616⟩, True.intro⟩, step101617⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22829 : Forces 13 101 9 [1,2,0,0,6,0,0,7,0,8,4,5] [] Required := by
  refine advance 10 12 ?_ step51267
  decide +kernel

theorem step10634 : Forces 13 101 8 [1,2,0,0,6,0,0,7,0,0,4,5] [] Required := by
  refine splitGap ?_ step22823 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22824⟩, step22825⟩, True.intro⟩, step22826⟩, step22827⟩, True.intro⟩, step22828⟩, step22829⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
