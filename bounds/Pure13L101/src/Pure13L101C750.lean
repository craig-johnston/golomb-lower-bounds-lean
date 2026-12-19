import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step31436 : Forces 13 101 9 [1,0,0,0,6,0,7,4,0,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x659312812939320c51e5962882),(1,p 0x65925281293911cc51a4922082),(1,p 0x32992940f18c51638e1882)] ?_
  decide +kernel

theorem step121954 : Forces 13 101 11 [1,8,0,0,6,0,7,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step283433 : Forces 13 101 13 [1,8,10,0,6,0,7,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step283434 : Forces 13 101 13 [1,8,10,12,6,0,7,4,0,0,2,3] [] Required := by
  refine collision 1 3 3 5 18 ?_
  decide +kernel

theorem step283435 : Forces 13 101 13 [1,8,10,0,6,12,7,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step283436 : Forces 13 101 13 [1,8,10,0,6,0,7,4,12,0,2,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c931488c41852082902)] ?_
  decide +kernel

theorem step365844 : Forces 13 101 14 [1,8,10,0,6,0,7,4,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step365845 : Forces 13 101 14 [1,8,10,13,6,0,7,4,0,12,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step365846 : Forces 13 101 14 [1,8,10,0,6,13,7,4,0,12,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step365847 : Forces 13 101 14 [1,8,10,0,6,0,7,4,13,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step283437 : Forces 13 101 13 [1,8,10,0,6,0,7,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step365844 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step365845⟩, True.intro⟩, step365846⟩, True.intro⟩, True.intro⟩, step365847⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194674 : Forces 13 101 12 [1,8,10,0,6,0,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283434⟩, True.intro⟩, step283435⟩, True.intro⟩, True.intro⟩, step283436⟩, step283437⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121955 : Forces 13 101 11 [1,8,10,0,6,0,7,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step194674
  decide +kernel

theorem step283438 : Forces 13 101 13 [1,8,0,10,6,0,7,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step365848 : Forces 13 101 14 [1,8,12,10,6,0,7,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step365849 : Forces 13 101 14 [1,8,12,10,6,13,7,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 20 ?_
  decide +kernel

theorem step365850 : Forces 13 101 14 [1,8,12,10,6,0,7,4,13,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c99062883103186)] ?_
  decide +kernel

theorem step412622 : Forces 13 101 15 [1,8,12,10,6,0,7,4,0,13,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step412623 : Forces 13 101 15 [1,8,12,10,6,14,7,4,0,13,2,3] [] Required := by
  refine collision 0 3 5 7 21 ?_
  decide +kernel

theorem step412624 : Forces 13 101 15 [1,8,12,10,6,0,7,4,14,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step365851 : Forces 13 101 14 [1,8,12,10,6,0,7,4,0,13,2,3] [] Required := by
  refine splitGap ?_ step412622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412623⟩, True.intro⟩, True.intro⟩, step412624⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283439 : Forces 13 101 13 [1,8,12,10,6,0,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step365848 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365849⟩, True.intro⟩, True.intro⟩, step365850⟩, step365851⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365852 : Forces 13 101 14 [1,8,0,10,6,12,7,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step365853 : Forces 13 101 14 [1,8,13,10,6,12,7,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step365854 : Forces 13 101 14 [1,8,0,10,6,12,7,4,13,0,2,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step365855 : Forces 13 101 14 [1,8,0,10,6,12,7,4,0,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step283440 : Forces 13 101 13 [1,8,0,10,6,12,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step365852 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365853⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365854⟩, step365855⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283441 : Forces 13 101 13 [1,8,0,10,6,0,7,4,12,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step365856 : Forces 13 101 14 [1,8,0,10,6,0,7,4,0,12,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step436025 : Forces 13 101 16 [1,8,13,10,6,0,7,4,0,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step436026 : Forces 13 101 16 [1,8,13,10,6,15,7,4,0,12,2,3] [] Required := by
  refine collision 0 3 5 7 22 ?_
  decide +kernel

theorem step436027 : Forces 13 101 16 [1,8,13,10,6,0,7,4,15,12,2,3] [] Required := by
  refine collision 0 4 8 12 32 ?_
  decide +kernel

theorem step412625 : Forces 13 101 15 [1,8,13,10,6,0,7,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step436025 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436026⟩, True.intro⟩, True.intro⟩, step436027⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365857 : Forces 13 101 14 [1,8,13,10,6,0,7,4,0,12,2,3] [] Required := by
  refine advance 9 11 ?_ step412625
  decide +kernel

theorem step436028 : Forces 13 101 16 [1,8,0,10,6,13,7,4,0,12,2,3] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436029 : Forces 13 101 16 [1,8,15,10,6,13,7,4,0,12,2,3] [] Required := by
  refine collision 0 3 5 8 24 ?_
  decide +kernel

theorem step436030 : Forces 13 101 16 [1,8,0,10,6,13,7,4,15,12,2,3] [] Required := by
  refine collision 3 6 8 11 29 ?_
  decide +kernel

theorem step412626 : Forces 13 101 15 [1,8,0,10,6,13,7,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step436028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436029⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436030⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365858 : Forces 13 101 14 [1,8,0,10,6,13,7,4,0,12,2,3] [] Required := by
  refine advance 9 11 ?_ step412626
  decide +kernel

theorem step365859 : Forces 13 101 14 [1,8,0,10,6,0,7,4,13,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step283442 : Forces 13 101 13 [1,8,0,10,6,0,7,4,0,12,2,3] [] Required := by
  refine splitGap ?_ step365856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365857⟩, True.intro⟩, True.intro⟩, step365858⟩, True.intro⟩, True.intro⟩, step365859⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194675 : Forces 13 101 12 [1,8,0,10,6,0,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283438 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283439⟩, True.intro⟩, True.intro⟩, step283440⟩, True.intro⟩, True.intro⟩, step283441⟩, step283442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121956 : Forces 13 101 11 [1,8,0,10,6,0,7,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step194675
  decide +kernel

theorem step121957 : Forces 13 101 11 [1,8,0,0,6,10,7,4,0,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1964c4a05a4e252612929134518828c2),(1,p 0x653252812938d24318818c2),(2,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step121958 : Forces 13 101 11 [1,8,0,0,6,0,7,4,10,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c99262913c518828c2),(416,p 0x19314918a40c51c992628f34518828c2)] ?_
  decide +kernel

theorem step121959 : Forces 13 101 11 [1,8,0,0,6,0,7,4,0,10,2,3] [] Required := by
  refine priced 1 [(1,p 0x4a5218c61218c6)] ?_
  decide +kernel

theorem step66581 : Forces 13 101 10 [1,8,0,0,6,0,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121955⟩, step121956⟩, True.intro⟩, step121957⟩, True.intro⟩, True.intro⟩, step121958⟩, step121959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31437 : Forces 13 101 9 [1,8,0,0,6,0,7,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step66581
  decide +kernel

theorem step66582 : Forces 13 101 10 [1,0,8,0,6,0,7,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f1483162882),(1,p 0x32c92940949c88e628d1083122082),(1,p 0x65325281e318a14840e1882)] ?_
  decide +kernel

theorem step283443 : Forces 13 101 13 [1,9,8,0,6,0,7,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step283444 : Forces 13 101 13 [1,9,8,12,6,0,7,4,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 18 ?_
  decide +kernel

theorem step283445 : Forces 13 101 13 [1,9,8,0,6,12,7,4,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step283446 : Forces 13 101 13 [1,9,8,0,6,0,7,4,12,0,2,3] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e4c931488c41852082902)] ?_
  decide +kernel

theorem step283447 : Forces 13 101 13 [1,9,8,0,6,0,7,4,0,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step194676 : Forces 13 101 12 [1,9,8,0,6,0,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283444⟩, True.intro⟩, step283445⟩, True.intro⟩, True.intro⟩, step283446⟩, step283447⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121960 : Forces 13 101 11 [1,9,8,0,6,0,7,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step194676
  decide +kernel

theorem step66583 : Forces 13 101 10 [1,9,8,0,6,0,7,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121960
  decide +kernel

theorem step66584 : Forces 13 101 10 [1,0,8,9,6,0,7,4,0,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1964c4a05a4e448314418818c3162882),(1,p 0x1964c4a04a4e448314418818c3162882),(2,p 0xa1082)] ?_
  decide +kernel

theorem step66585 : Forces 13 101 10 [1,0,8,0,6,9,7,4,0,0,2,3] [] Required := by
  refine priced 10003 [(156,p 0x1964c4a0624e29261292911c831a3082),(156,p 0x1964c4a0624e25261292911c831a3082),(157,p 0x1964c4a0624e25261292911c83162882),(469,p 0x653252812938b10830e1882),(937,p 0xca64a5014840e1882)] ?_
  decide +kernel

theorem step66586 : Forces 13 101 10 [1,0,8,0,6,0,7,4,9,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0x19314918a40c51c99262911c83162882),(416,p 0x19314918a40c51c992628f1883162882)] ?_
  decide +kernel

theorem step66587 : Forces 13 101 10 [1,0,8,0,6,0,7,4,0,9,2,3] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step31438 : Forces 13 101 9 [1,0,8,0,6,0,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66582 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66583⟩, True.intro⟩, step66584⟩, True.intro⟩, step66585⟩, True.intro⟩, True.intro⟩, step66586⟩, step66587⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66588 : Forces 13 101 10 [1,0,0,8,6,0,7,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c99062873105962882),(1,p 0x32c92940949c88e62863104922082),(1,p 0xca64a503c631438e1882)] ?_
  decide +kernel

theorem step283448 : Forces 13 101 13 [1,9,0,8,6,0,7,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step365860 : Forces 13 101 14 [1,9,12,8,6,0,7,4,0,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step365861 : Forces 13 101 14 [1,9,12,8,6,13,7,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 7 20 ?_
  decide +kernel

theorem step365862 : Forces 13 101 14 [1,9,12,8,6,0,7,4,13,0,2,3] [] Required := by
  refine priced 11 [(1,p 0x19314918a40b51c99062883103186)] ?_
  decide +kernel

theorem step445793 : Forces 13 101 17 [1,9,12,8,6,0,7,4,0,13,2,3] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step445794 : Forces 13 101 17 [1,9,12,8,6,16,7,4,0,13,2,3] [] Required := by
  refine collision 1 4 4 7 29 ?_
  decide +kernel

theorem step445795 : Forces 13 101 17 [1,9,12,8,6,0,7,4,16,13,2,3] [] Required := by
  refine collision 1 4 8 10 29 ?_
  decide +kernel

theorem step436031 : Forces 13 101 16 [1,9,12,8,6,0,7,4,0,13,2,3] [] Required := by
  refine splitGap ?_ step445793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445794⟩, True.intro⟩, True.intro⟩, step445795⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step412627 : Forces 13 101 15 [1,9,12,8,6,0,7,4,0,13,2,3] [] Required := by
  refine advance 9 11 ?_ step436031
  decide +kernel

theorem step365863 : Forces 13 101 14 [1,9,12,8,6,0,7,4,0,13,2,3] [] Required := by
  refine advance 3 5 ?_ step412627
  decide +kernel

theorem step283449 : Forces 13 101 13 [1,9,12,8,6,0,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step365860 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365861⟩, True.intro⟩, True.intro⟩, step365862⟩, step365863⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283450 : Forces 13 101 13 [1,9,0,8,6,12,7,4,0,0,2,3] [] Required := by
  refine priced 9998 [(789,p 0x32c98940b49c4a4c3c518828c2),(132,p 0x195494a04a4e2c418820c2),(395,p 0xb52818c6)] ?_
  decide +kernel

theorem step283451 : Forces 13 101 13 [1,9,0,8,6,0,7,4,12,0,2,3] [] Required := by
  refine priced 9997 [(417,p 0xc98a48c520628e4c931441883c518828c2),(416,p 0xc98a48c520628e4c8314418834518828c2)] ?_
  decide +kernel

theorem step283452 : Forces 13 101 13 [1,9,0,8,6,0,7,4,0,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step194677 : Forces 13 101 12 [1,9,0,8,6,0,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283448 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283449⟩, True.intro⟩, True.intro⟩, step283450⟩, True.intro⟩, True.intro⟩, step283451⟩, step283452⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121961 : Forces 13 101 11 [1,9,0,8,6,0,7,4,0,0,2,3] [] Required := by
  refine advance 6 8 ?_ step194677
  decide +kernel

theorem step66589 : Forces 13 101 10 [1,9,0,8,6,0,7,4,0,0,2,3] [] Required := by
  refine advance 0 2 ?_ step121961
  decide +kernel

theorem step66590 : Forces 13 101 10 [1,0,9,8,6,0,7,4,0,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1964c4a05a4e448314418818c3162882),(1,p 0x1964c4a04a4e448314418818c3162882),(2,p 0xa1082)] ?_
  decide +kernel

theorem step66591 : Forces 13 101 10 [1,0,0,8,6,9,7,4,0,0,2,3] [] Required := by
  refine priced 10000 [(625,p 0xcb26250312714930949489a3082),(312,p 0x194c94a038e1882),(313,p 0xc52838a1082)] ?_
  decide +kernel

theorem step66592 : Forces 13 101 10 [1,0,0,8,6,0,7,4,9,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step66593 : Forces 13 101 10 [1,0,0,8,6,0,7,4,0,9,2,3] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step31439 : Forces 13 101 9 [1,0,0,8,6,0,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step66588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step66589⟩, step66590⟩, True.intro⟩, True.intro⟩, step66591⟩, True.intro⟩, True.intro⟩, step66592⟩, step66593⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31440 : Forces 13 101 9 [1,0,0,0,6,8,7,4,0,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x32c98940c49c624c31252689e3882),(833,p 0xca64a5025271a38e1882),(833,p 0x65325281638e1882)] ?_
  decide +kernel

theorem step31441 : Forces 13 101 9 [1,0,0,0,6,0,7,4,8,0,2,3] [] Required := by
  refine priced 9997 [(476,p 0x326292314818a39324c51e6962882),(476,p 0x19314918a41320c51e5962882),(238,p 0x34631438a1082),(715,p 0x38a1082)] ?_
  decide +kernel

theorem step31442 : Forces 13 101 9 [1,0,0,0,6,0,7,4,0,8,2,3] [] Required := by
  refine priced 9998 [(714,p 0x19312818939320c51e6962882),(715,p 0x12948d18c51238a1082),(1428,p 0x18c61238a1082),(714,p 0x18c6)] ?_
  decide +kernel

theorem step14239 : Forces 13 101 8 [1,0,0,0,6,0,7,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step31436 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31437⟩, step31438⟩, step31439⟩, True.intro⟩, step31440⟩, True.intro⟩, True.intro⟩, step31441⟩, step31442⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14240 : Forces 13 101 8 [1,0,0,0,6,0,0,4,7,0,2,3] [] Required := by
  refine priced 10 [(1,p 0x64c524629055324c51a6962882)] ?_
  decide +kernel

theorem step31443 : Forces 13 101 9 [1,0,0,0,6,0,0,4,0,7,2,3] [8] Required := by
  refine priced 18 [(1,p 0x3262504d320c51e5962882),(1,p 0x324a504d11cc51a4922082),(1,p 0x264a5044f18c51638e1882)] ?_
  decide +kernel

theorem step31444 : Forces 13 101 9 [1,8,0,0,6,0,0,4,0,7,2,3] [] Required := by
  refine collision 0 2 9 11 9 ?_
  decide +kernel

theorem step121962 : Forces 13 101 11 [1,0,8,0,6,0,0,4,0,7,2,3] [10] Required := by
  refine priced 18 [(1,p 0x19312826990628f1483162882),(1,p 0x1925282688e628d1083122082),(1,p 0x4c94a089e318a14840e1882)] ?_
  decide +kernel

theorem step121963 : Forces 13 101 11 [1,10,8,0,6,0,0,4,0,7,2,3] [] Required := by
  refine priced 10003 [(526,p 0xc98941544831468c41852082902),(527,p 0xc98941344831468a41852082902),(2105,p 0x1e318c)] ?_
  decide +kernel

theorem step121964 : Forces 13 101 11 [1,0,8,10,6,0,0,4,0,7,2,3] [] Required := by
  refine priced 10000 [(978,p 0xc989413448314398818c3162882),(109,p 0xc9894113c6314318818c3162882),(326,p 0x4a5244d18c50e1882)] ?_
  decide +kernel

theorem step194678 : Forces 13 101 12 [1,0,8,0,6,10,0,4,0,7,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f1483162882),(1,p 0xc92941320e60e728d1083122082),(1,p 0x1325282239cc14840e1882)] ?_
  decide +kernel

theorem step194679 : Forces 13 101 12 [1,11,8,0,6,10,0,4,0,7,2,3] [] Required := by
  refine collision 0 2 9 12 12 ?_
  decide +kernel

theorem step194680 : Forces 13 101 12 [1,0,8,11,6,10,0,4,0,7,2,3] [] Required := by
  refine priced 10000 [(1071,p 0x3262504c839841ca1ce4162882),(358,p 0x12949120e60e1882)] ?_
  decide +kernel

theorem step194681 : Forces 13 101 12 [1,0,8,0,6,10,11,4,0,7,2,3] [] Required := by
  refine priced 10000 [(556,p 0x19312812938d1883122082),(555,p 0x19312812938d1483122082),(1667,p 0x10840a1082)] ?_
  decide +kernel

theorem step194682 : Forces 13 101 12 [1,0,8,0,6,10,0,4,11,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e610728f1483162882),(1,p 0x1320e60e728d1083122082),(1,p 0x2239cc14840e1882)] ?_
  decide +kernel

theorem step121965 : Forces 13 101 11 [1,0,8,0,6,10,0,4,0,7,2,3] [] Required := by
  refine splitGap ?_ step194678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step194679⟩, True.intro⟩, step194680⟩, True.intro⟩, True.intro⟩, step194681⟩, True.intro⟩, step194682⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121966 : Forces 13 101 11 [1,0,8,0,6,0,10,4,0,7,2,3] [] Required := by
  refine priced 9998 [(357,p 0xc98940a49c890628d1883122082),(357,p 0xc98940949c890628d1883122082),(357,p 0xc98940949c890628d1483122082),(1786,p 0x318c10840a1082)] ?_
  decide +kernel

theorem step121967 : Forces 13 101 11 [1,0,8,0,6,0,0,4,10,7,2,3] [] Required := by
  refine priced 18 [(1,p 0x26990628f1483162882),(1,p 0x2688e628d1083122082),(1,p 0x89e318a14840e1882)] ?_
  decide +kernel

theorem step66594 : Forces 13 101 10 [1,0,8,0,6,0,0,4,0,7,2,3] [] Required := by
  refine splitGap ?_ step121962 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step121963⟩, True.intro⟩, step121964⟩, True.intro⟩, step121965⟩, step121966⟩, True.intro⟩, step121967⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step31445 : Forces 13 101 9 [1,0,8,0,6,0,0,4,0,7,2,3] [] Required := by
  refine advance 9 11 ?_ step66594
  decide +kernel

theorem step31446 : Forces 13 101 9 [1,0,0,8,6,0,0,4,0,7,2,3] [] Required := by
  refine priced 9998 [(357,p 0x1931282a89062883106962882),(714,p 0x1931282689062863105922082),(1429,p 0x3c631838a1082)] ?_
  decide +kernel

theorem step31447 : Forces 13 101 9 [1,0,0,0,6,8,0,4,0,7,2,3] [] Required := by
  refine priced 10000 [(1111,p 0x1931282641cc20e51a5922082),(556,p 0x20e71638a1082),(1111,p 0x1ce71238a1082),(555,p 0x18c6)] ?_
  decide +kernel

theorem step31448 : Forces 13 101 9 [1,0,0,0,6,0,8,4,0,7,2,3] [] Required := by
  refine collision 6 8 9 12 12 ?_
  decide +kernel

theorem step31449 : Forces 13 101 9 [1,0,0,0,6,0,0,4,8,7,2,3] [] Required := by
  refine collision 7 9 9 12 12 ?_
  decide +kernel

theorem step14241 : Forces 13 101 8 [1,0,0,0,6,0,0,4,0,7,2,3] [] Required := by
  refine splitGap ?_ step31443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step31444⟩, step31445⟩, step31446⟩, True.intro⟩, step31447⟩, step31448⟩, True.intro⟩, step31449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14242 : Forces 13 101 8 [1,0,0,0,0,6,0,4,0,0,2,3] [7] Required := by
  refine priced 18 [(1,p 0xcb262504c939889e5962882),(1,p 0xcb24a504c839879a4922082),(1,p 0xca64a5044739869638e1882)] ?_
  decide +kernel

theorem step66595 : Forces 13 101 10 [1,7,0,0,0,6,0,4,0,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step121968 : Forces 13 101 11 [1,7,9,0,0,6,0,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step194683 : Forces 13 101 12 [1,7,9,10,0,6,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step194684 : Forces 13 101 12 [1,7,9,10,11,6,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step194685 : Forces 13 101 12 [1,7,9,10,0,6,11,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step283453 : Forces 13 101 13 [1,7,9,10,0,6,0,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step365864 : Forces 13 101 14 [1,7,9,10,12,6,0,4,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step365865 : Forces 13 101 14 [1,7,9,10,12,6,13,4,11,0,2,3] [] Required := by
  refine collision 3 6 6 9 28 ?_
  decide +kernel

theorem step365866 : Forces 13 101 14 [1,7,9,10,12,6,0,4,11,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step283454 : Forces 13 101 13 [1,7,9,10,12,6,0,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step365864 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365865⟩, True.intro⟩, True.intro⟩, step365866⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283455 : Forces 13 101 13 [1,7,9,10,0,6,12,4,11,0,2,3] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step283456 : Forces 13 101 13 [1,7,9,10,0,6,0,4,11,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step194686 : Forces 13 101 12 [1,7,9,10,0,6,0,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step283453 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283454⟩, True.intro⟩, step283455⟩, True.intro⟩, True.intro⟩, step283456⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194687 : Forces 13 101 12 [1,7,9,10,0,6,0,4,0,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121969 : Forces 13 101 11 [1,7,9,10,0,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194683 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194684⟩, True.intro⟩, step194685⟩, True.intro⟩, step194686⟩, step194687⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121970 : Forces 13 101 11 [1,7,9,0,10,6,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step121971 : Forces 13 101 11 [1,7,9,0,0,6,10,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step194688 : Forces 13 101 12 [1,7,9,0,0,6,0,4,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step283457 : Forces 13 101 13 [1,7,9,11,0,6,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step365867 : Forces 13 101 14 [1,7,9,11,12,6,0,4,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step365868 : Forces 13 101 14 [1,7,9,11,12,6,13,4,10,0,2,3] [] Required := by
  refine collision 1 4 6 9 27 ?_
  decide +kernel

theorem step365869 : Forces 13 101 14 [1,7,9,11,12,6,0,4,10,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step283458 : Forces 13 101 13 [1,7,9,11,12,6,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step365867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365868⟩, True.intro⟩, True.intro⟩, step365869⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283459 : Forces 13 101 13 [1,7,9,11,0,6,12,4,10,0,2,3] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step283460 : Forces 13 101 13 [1,7,9,11,0,6,0,4,10,12,2,3] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step194689 : Forces 13 101 12 [1,7,9,11,0,6,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step283457 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283458⟩, True.intro⟩, step283459⟩, True.intro⟩, True.intro⟩, step283460⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194690 : Forces 13 101 12 [1,7,9,0,11,6,0,4,10,0,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step194691 : Forces 13 101 12 [1,7,9,0,0,6,11,4,10,0,2,3] [] Required := by
  refine collision 0 3 5 7 17 ?_
  decide +kernel

theorem step194692 : Forces 13 101 12 [1,7,9,0,0,6,0,4,10,11,2,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step121972 : Forces 13 101 11 [1,7,9,0,0,6,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step194688 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194689⟩, step194690⟩, True.intro⟩, step194691⟩, True.intro⟩, True.intro⟩, step194692⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194693 : Forces 13 101 12 [1,7,9,0,0,6,0,4,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62278a41852082902),(1,p 0xc92941320e61e68841842082102),(1,p 0x99294111ce61a2908)] ?_
  decide +kernel

theorem step365870 : Forces 13 101 14 [1,7,9,11,0,6,0,4,0,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step412628 : Forces 13 101 15 [1,7,9,11,13,6,0,4,0,10,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step412629 : Forces 13 101 15 [1,7,9,11,13,6,14,4,0,10,2,3] [] Required := by
  refine collision 3 5 5 8 24 ?_
  decide +kernel

theorem step412630 : Forces 13 101 15 [1,7,9,11,13,6,0,4,14,10,2,3] [] Required := by
  refine collision 3 5 8 10 24 ?_
  decide +kernel

theorem step365871 : Forces 13 101 14 [1,7,9,11,13,6,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step412628 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412629⟩, True.intro⟩, step412630⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step365872 : Forces 13 101 14 [1,7,9,11,0,6,13,4,0,10,2,3] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step365873 : Forces 13 101 14 [1,7,9,11,0,6,0,4,13,10,2,3] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step283461 : Forces 13 101 13 [1,7,9,11,0,6,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step365870 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365871⟩, True.intro⟩, step365872⟩, True.intro⟩, step365873⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194694 : Forces 13 101 12 [1,7,9,11,0,6,0,4,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step283461
  decide +kernel

theorem step194695 : Forces 13 101 12 [1,7,9,0,11,6,0,4,0,10,2,3] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step194696 : Forces 13 101 12 [1,7,9,0,0,6,11,4,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step194697 : Forces 13 101 12 [1,7,9,0,0,6,0,4,11,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step121973 : Forces 13 101 11 [1,7,9,0,0,6,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step194693 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194694⟩, step194695⟩, True.intro⟩, step194696⟩, True.intro⟩, step194697⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66596 : Forces 13 101 10 [1,7,9,0,0,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step121969⟩, step121970⟩, True.intro⟩, step121971⟩, True.intro⟩, step121972⟩, step121973⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121974 : Forces 13 101 11 [1,7,0,9,0,6,0,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step194698 : Forces 13 101 12 [1,7,10,9,0,6,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a099273111ca40a51852882942),(1,p 0x32c92941320e61e3148),(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step194699 : Forces 13 101 12 [1,7,10,9,11,6,0,4,0,0,2,3] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step194700 : Forces 13 101 12 [1,7,10,9,0,6,11,4,0,0,2,3] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step283462 : Forces 13 101 13 [1,7,10,9,0,6,0,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step283463 : Forces 13 101 13 [1,7,10,9,12,6,0,4,11,0,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step283464 : Forces 13 101 13 [1,7,10,9,0,6,12,4,11,0,2,3] [] Required := by
  refine collision 0 4 6 9 27 ?_
  decide +kernel

theorem step283465 : Forces 13 101 13 [1,7,10,9,0,6,0,4,11,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step194701 : Forces 13 101 12 [1,7,10,9,0,6,0,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step283462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283463⟩, True.intro⟩, step283464⟩, True.intro⟩, True.intro⟩, step283465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283466 : Forces 13 101 13 [1,7,10,9,0,6,0,4,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step283467 : Forces 13 101 13 [1,7,10,9,12,6,0,4,0,11,2,3] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step283468 : Forces 13 101 13 [1,7,10,9,0,6,12,4,0,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step283469 : Forces 13 101 13 [1,7,10,9,0,6,0,4,12,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step194702 : Forces 13 101 12 [1,7,10,9,0,6,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step283466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283467⟩, True.intro⟩, step283468⟩, True.intro⟩, step283469⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121975 : Forces 13 101 11 [1,7,10,9,0,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194698 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194699⟩, True.intro⟩, step194700⟩, True.intro⟩, step194701⟩, step194702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194703 : Forces 13 101 12 [1,7,0,9,10,6,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step194704 : Forces 13 101 12 [1,7,11,9,10,6,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step283470 : Forces 13 101 13 [1,7,0,9,10,6,11,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step283471 : Forces 13 101 13 [1,7,12,9,10,6,11,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step283472 : Forces 13 101 13 [1,7,0,9,10,6,11,4,12,0,2,3] [] Required := by
  refine collision 4 6 7 9 16 ?_
  decide +kernel

theorem step283473 : Forces 13 101 13 [1,7,0,9,10,6,11,4,0,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step194705 : Forces 13 101 12 [1,7,0,9,10,6,11,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283470 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283471⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283472⟩, step283473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283474 : Forces 13 101 13 [1,7,0,9,10,6,0,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step283475 : Forces 13 101 13 [1,7,12,9,10,6,0,4,11,0,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step283476 : Forces 13 101 13 [1,7,0,9,10,6,12,4,11,0,2,3] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step283477 : Forces 13 101 13 [1,7,0,9,10,6,0,4,11,12,2,3] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step194706 : Forces 13 101 12 [1,7,0,9,10,6,0,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step283474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283475⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283476⟩, True.intro⟩, True.intro⟩, step283477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194707 : Forces 13 101 12 [1,7,0,9,10,6,0,4,0,11,2,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step121976 : Forces 13 101 11 [1,7,0,9,10,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194704⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194705⟩, True.intro⟩, step194706⟩, step194707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194708 : Forces 13 101 12 [1,7,0,9,0,6,10,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step194709 : Forces 13 101 12 [1,7,11,9,0,6,10,4,0,0,2,3] [] Required := by
  refine collision 2 4 5 8 20 ?_
  decide +kernel

theorem step194710 : Forces 13 101 12 [1,7,0,9,11,6,10,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step283478 : Forces 13 101 13 [1,7,0,9,0,6,10,4,11,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step283479 : Forces 13 101 13 [1,7,12,9,0,6,10,4,11,0,2,3] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step365874 : Forces 13 101 14 [1,7,0,9,12,6,10,4,11,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step365875 : Forces 13 101 14 [1,7,13,9,12,6,10,4,11,0,2,3] [] Required := by
  refine collision 1 3 5 8 20 ?_
  decide +kernel

theorem step365876 : Forces 13 101 14 [1,7,0,9,12,6,10,4,11,13,2,3] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step283480 : Forces 13 101 13 [1,7,0,9,12,6,10,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step365874 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365875⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365876⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283481 : Forces 13 101 13 [1,7,0,9,0,6,10,4,11,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step194711 : Forces 13 101 12 [1,7,0,9,0,6,10,4,11,0,2,3] [] Required := by
  refine splitGap ?_ step283478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283479⟩, True.intro⟩, step283480⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283481⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194712 : Forces 13 101 12 [1,7,0,9,0,6,10,4,0,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step121977 : Forces 13 101 11 [1,7,0,9,0,6,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194709⟩, True.intro⟩, step194710⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194711⟩, step194712⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194713 : Forces 13 101 12 [1,7,0,9,0,6,0,4,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step283482 : Forces 13 101 13 [1,7,11,9,0,6,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step283483 : Forces 13 101 13 [1,7,11,9,12,6,0,4,10,0,2,3] [] Required := by
  refine collision 1 3 4 6 18 ?_
  decide +kernel

theorem step283484 : Forces 13 101 13 [1,7,11,9,0,6,12,4,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step283485 : Forces 13 101 13 [1,7,11,9,0,6,0,4,10,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step194714 : Forces 13 101 12 [1,7,11,9,0,6,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step283482 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283483⟩, True.intro⟩, step283484⟩, True.intro⟩, True.intro⟩, step283485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283486 : Forces 13 101 13 [1,7,0,9,11,6,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step283487 : Forces 13 101 13 [1,7,12,9,11,6,0,4,10,0,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step283488 : Forces 13 101 13 [1,7,0,9,11,6,12,4,10,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step283489 : Forces 13 101 13 [1,7,0,9,11,6,0,4,10,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step194715 : Forces 13 101 12 [1,7,0,9,11,6,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step283486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283487⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283488⟩, True.intro⟩, True.intro⟩, step283489⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283490 : Forces 13 101 13 [1,7,0,9,0,6,11,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step283491 : Forces 13 101 13 [1,7,12,9,0,6,11,4,10,0,2,3] [] Required := by
  refine collision 2 4 5 8 21 ?_
  decide +kernel

theorem step283492 : Forces 13 101 13 [1,7,0,9,12,6,11,4,10,0,2,3] [] Required := by
  refine collision 3 5 5 8 21 ?_
  decide +kernel

theorem step283493 : Forces 13 101 13 [1,7,0,9,0,6,11,4,10,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step194716 : Forces 13 101 12 [1,7,0,9,0,6,11,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step283490 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283491⟩, True.intro⟩, step283492⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283493⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194717 : Forces 13 101 12 [1,7,0,9,0,6,0,4,10,11,2,3] [] Required := by
  refine priced 10003 [(1429,p 0x1320e61e31482c418820c2),(1428,p 0x739c294a)] ?_
  decide +kernel

theorem step121978 : Forces 13 101 11 [1,7,0,9,0,6,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step194713 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194714⟩, True.intro⟩, step194715⟩, True.intro⟩, step194716⟩, True.intro⟩, True.intro⟩, step194717⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194718 : Forces 13 101 12 [1,7,0,9,0,6,0,4,0,10,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step365877 : Forces 13 101 14 [1,7,11,9,0,6,0,4,0,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a099273111ca40a51852882942),(1,p 0xc92941320e61e3148),(1,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step365878 : Forces 13 101 14 [1,7,11,9,13,6,0,4,0,10,2,3] [] Required := by
  refine collision 0 3 4 6 19 ?_
  decide +kernel

theorem step365879 : Forces 13 101 14 [1,7,11,9,0,6,13,4,0,10,2,3] [] Required := by
  refine collision 0 3 5 7 19 ?_
  decide +kernel

theorem step365880 : Forces 13 101 14 [1,7,11,9,0,6,0,4,13,10,2,3] [] Required := by
  refine collision 0 4 8 12 28 ?_
  decide +kernel

theorem step283494 : Forces 13 101 13 [1,7,11,9,0,6,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step365877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365878⟩, True.intro⟩, step365879⟩, True.intro⟩, step365880⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194719 : Forces 13 101 12 [1,7,11,9,0,6,0,4,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step283494
  decide +kernel

theorem step365881 : Forces 13 101 14 [1,7,0,9,11,6,0,4,0,10,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step365882 : Forces 13 101 14 [1,7,13,9,11,6,0,4,0,10,2,3] [] Required := by
  refine collision 1 3 3 5 20 ?_
  decide +kernel

theorem step365883 : Forces 13 101 14 [1,7,0,9,11,6,13,4,0,10,2,3] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step365884 : Forces 13 101 14 [1,7,0,9,11,6,0,4,13,10,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step283495 : Forces 13 101 13 [1,7,0,9,11,6,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step365881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step365882⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365883⟩, True.intro⟩, step365884⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194720 : Forces 13 101 12 [1,7,0,9,11,6,0,4,0,10,2,3] [] Required := by
  refine advance 9 11 ?_ step283495
  decide +kernel

theorem step194721 : Forces 13 101 12 [1,7,0,9,0,6,11,4,0,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step194722 : Forces 13 101 12 [1,7,0,9,0,6,0,4,11,10,2,3] [] Required := by
  refine collision 7 9 9 12 15 ?_
  decide +kernel

theorem step121979 : Forces 13 101 11 [1,7,0,9,0,6,0,4,0,10,2,3] [] Required := by
  refine splitGap ?_ step194718 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194719⟩, True.intro⟩, step194720⟩, True.intro⟩, step194721⟩, True.intro⟩, step194722⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step66597 : Forces 13 101 10 [1,7,0,9,0,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121975⟩, True.intro⟩, step121976⟩, True.intro⟩, step121977⟩, True.intro⟩, step121978⟩, step121979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121980 : Forces 13 101 11 [1,7,0,0,9,6,0,4,0,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e610728f2c518828c2),(1,p 0x32c92941320e60e728d24418820c2),(1,p 0x194c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step194723 : Forces 13 101 12 [1,7,10,0,9,6,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839478a41852082902),(1,p 0x196494a0990730739468841842082102),(1,p 0xca64a504473982908)] ?_
  decide +kernel

theorem step283496 : Forces 13 101 13 [1,7,10,11,9,6,0,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c8),(1,p 0xcb24a504c839839ca),(1,p 0x65325282239cc)] ?_
  decide +kernel

theorem step283497 : Forces 13 101 13 [1,7,10,11,9,6,12,4,0,0,2,3] [] Required := by
  refine collision 0 3 5 7 18 ?_
  decide +kernel

theorem step283498 : Forces 13 101 13 [1,7,10,11,9,6,0,4,12,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c8)] ?_
  decide +kernel

theorem step283499 : Forces 13 101 13 [1,7,10,11,9,6,0,4,0,12,2,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step194724 : Forces 13 101 12 [1,7,10,11,9,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283497⟩, True.intro⟩, step283498⟩, step283499⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194725 : Forces 13 101 12 [1,7,10,0,9,6,11,4,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step194726 : Forces 13 101 12 [1,7,10,0,9,6,0,4,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step283500 : Forces 13 101 13 [1,7,10,0,9,6,0,4,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839478a41852082902),(1,p 0x6494a0990730739468841842082102),(1,p 0x264a504473982908)] ?_
  decide +kernel

theorem step412631 : Forces 13 101 15 [1,7,10,12,9,6,0,4,0,11,2,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c8),(1,p 0x324a504c839839ca),(1,p 0x1325282239cc)] ?_
  decide +kernel

theorem step412632 : Forces 13 101 15 [1,7,10,12,9,6,14,4,0,11,2,3] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step412633 : Forces 13 101 15 [1,7,10,12,9,6,0,4,14,11,2,3] [] Required := by
  refine collision 0 4 8 12 30 ?_
  decide +kernel

theorem step365885 : Forces 13 101 14 [1,7,10,12,9,6,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step412631 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step412632⟩, True.intro⟩, step412633⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283501 : Forces 13 101 13 [1,7,10,12,9,6,0,4,0,11,2,3] [] Required := by
  refine advance 9 11 ?_ step365885
  decide +kernel

theorem step283502 : Forces 13 101 13 [1,7,10,0,9,6,12,4,0,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step283503 : Forces 13 101 13 [1,7,10,0,9,6,0,4,12,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step194727 : Forces 13 101 12 [1,7,10,0,9,6,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step283500 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283501⟩, True.intro⟩, True.intro⟩, step283502⟩, True.intro⟩, step283503⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121981 : Forces 13 101 11 [1,7,10,0,9,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step194724⟩, True.intro⟩, True.intro⟩, step194725⟩, True.intro⟩, step194726⟩, step194727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194728 : Forces 13 101 12 [1,7,0,10,9,6,0,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a0992730839439c82c518828c2),(1,p 0xcb24a504c839839ca24418820c2),(1,p 0x65325282239cc1c318818c2)] ?_
  decide +kernel

theorem step194729 : Forces 13 101 12 [1,7,11,10,9,6,0,4,0,0,2,3] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step194730 : Forces 13 101 12 [1,7,0,10,9,6,11,4,0,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step194731 : Forces 13 101 12 [1,7,0,10,9,6,0,4,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step283504 : Forces 13 101 13 [1,7,0,10,9,6,0,4,0,11,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step283505 : Forces 13 101 13 [1,7,12,10,9,6,0,4,0,11,2,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step283506 : Forces 13 101 13 [1,7,0,10,9,6,12,4,0,11,2,3] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step283507 : Forces 13 101 13 [1,7,0,10,9,6,0,4,12,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step194732 : Forces 13 101 12 [1,7,0,10,9,6,0,4,0,11,2,3] [] Required := by
  refine splitGap ?_ step283504 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283505⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283506⟩, True.intro⟩, step283507⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121982 : Forces 13 101 11 [1,7,0,10,9,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194729⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194730⟩, True.intro⟩, step194731⟩, step194732⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194733 : Forces 13 101 12 [1,7,0,0,9,6,10,4,0,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xcb26250252712930f2c518828c2),(1,p 0x659252812938d24418820c2),(1,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step283508 : Forces 13 101 13 [1,7,11,0,9,6,10,4,0,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x659312812938949878a41852082902),(1,p 0x32c92940949c68841842082102),(1,p 0x194c94a02908)] ?_
  decide +kernel

theorem step283509 : Forces 13 101 13 [1,7,11,12,9,6,10,4,0,0,2,3] [] Required := by
  refine priced 10003 [(667,p 0x65931281293894984a4a),(1333,p 0xca64a50)] ?_
  decide +kernel

theorem step283510 : Forces 13 101 13 [1,7,11,0,9,6,10,4,12,0,2,3] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step283511 : Forces 13 101 13 [1,7,11,0,9,6,10,4,0,12,2,3] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step194734 : Forces 13 101 12 [1,7,11,0,9,6,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step283508 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283509⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283510⟩, step283511⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194735 : Forces 13 101 12 [1,7,0,11,9,6,10,4,0,0,2,3] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step194736 : Forces 13 101 12 [1,7,0,0,9,6,10,4,11,0,2,3] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step194737 : Forces 13 101 12 [1,7,0,0,9,6,10,4,0,11,2,3] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step121983 : Forces 13 101 11 [1,7,0,0,9,6,10,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step194733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194734⟩, step194735⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step194736⟩, step194737⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194738 : Forces 13 101 12 [1,7,0,0,9,6,0,4,10,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step283512 : Forces 13 101 13 [1,7,11,0,9,6,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839478a41852082902),(1,p 0x64c524990730739468841842082102),(1,p 0x62944473982908)] ?_
  decide +kernel

theorem step365886 : Forces 13 101 14 [1,7,11,12,9,6,0,4,10,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step365887 : Forces 13 101 14 [1,7,11,12,9,6,13,4,10,0,2,3] [] Required := by
  refine collision 3 6 6 9 27 ?_
  decide +kernel

theorem step365888 : Forces 13 101 14 [1,7,11,12,9,6,0,4,10,13,2,3] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step283513 : Forces 13 101 13 [1,7,11,12,9,6,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step365886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step365887⟩, True.intro⟩, True.intro⟩, step365888⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283514 : Forces 13 101 13 [1,7,11,0,9,6,12,4,10,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step283515 : Forces 13 101 13 [1,7,11,0,9,6,0,4,10,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step194739 : Forces 13 101 12 [1,7,11,0,9,6,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step283512 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step283513⟩, True.intro⟩, True.intro⟩, step283514⟩, True.intro⟩, True.intro⟩, step283515⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step283516 : Forces 13 101 13 [1,7,0,11,9,6,0,4,10,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step283517 : Forces 13 101 13 [1,7,12,11,9,6,0,4,10,0,2,3] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step283518 : Forces 13 101 13 [1,7,0,11,9,6,12,4,10,0,2,3] [] Required := by
  refine collision 3 6 6 9 26 ?_
  decide +kernel

theorem step283519 : Forces 13 101 13 [1,7,0,11,9,6,0,4,10,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step194740 : Forces 13 101 12 [1,7,0,11,9,6,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step283516 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step283517⟩, True.intro⟩, True.intro⟩, True.intro⟩, step283518⟩, True.intro⟩, True.intro⟩, step283519⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step194741 : Forces 13 101 12 [1,7,0,0,9,6,11,4,10,0,2,3] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step194742 : Forces 13 101 12 [1,7,0,0,9,6,0,4,10,11,2,3] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step121984 : Forces 13 101 11 [1,7,0,0,9,6,0,4,10,0,2,3] [] Required := by
  refine splitGap ?_ step194738 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step194739⟩, step194740⟩, True.intro⟩, True.intro⟩, step194741⟩, True.intro⟩, True.intro⟩, step194742⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step121985 : Forces 13 101 11 [1,7,0,0,9,6,0,4,0,10,2,3] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step66598 : Forces 13 101 10 [1,7,0,0,9,6,0,4,0,0,2,3] [] Required := by
  refine splitGap ?_ step121980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step121981⟩, step121982⟩, True.intro⟩, True.intro⟩, step121983⟩, True.intro⟩, step121984⟩, step121985⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
