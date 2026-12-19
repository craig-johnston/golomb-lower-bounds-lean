import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step59443 : Forces 13 101 10 [1,5,0,0,0,0,2,0,0,8,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step59444 : Forces 13 101 10 [1,5,9,0,0,0,2,0,0,8,4,3] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step111884 : Forces 13 101 11 [1,5,0,9,0,0,2,0,0,8,4,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step111885 : Forces 13 101 11 [1,5,10,9,0,0,2,0,0,8,4,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step179585 : Forces 13 101 12 [1,5,0,9,10,0,2,0,0,8,4,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step179586 : Forces 13 101 12 [1,5,11,9,10,0,2,0,0,8,4,3] [] Required := by
  refine priced 2 [(1,p 0x1344841c398c)] ?_
  decide +kernel

theorem step407988 : Forces 13 101 15 [1,5,0,9,10,11,2,0,0,8,4,3] [14] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step407989 : Forces 13 101 15 [1,5,14,9,10,11,2,0,0,8,4,3] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step407990 : Forces 13 101 15 [1,5,0,9,10,11,2,14,0,8,4,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step445066 : Forces 13 101 17 [1,5,0,9,10,11,2,0,14,8,4,3] [16] Required := by
  refine priced 18 [(1,p 0xc928389418420a2c518828c2),(1,p 0x4c941c420c24418820c2),(1,p 0x26420e1c318818c2)] ?_
  decide +kernel

theorem step445067 : Forces 13 101 17 [1,5,16,9,10,11,2,0,14,8,4,3] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step445068 : Forces 13 101 17 [1,5,0,9,10,11,2,16,14,8,4,3] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step433789 : Forces 13 101 16 [1,5,0,9,10,11,2,0,14,8,4,3] [] Required := by
  refine splitGap ?_ step445066 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445067⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445068⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407991 : Forces 13 101 15 [1,5,0,9,10,11,2,0,14,8,4,3] [] Required := by
  refine advance 9 12 ?_ step433789
  decide +kernel

theorem step357219 : Forces 13 101 14 [1,5,0,9,10,11,2,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step407988 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step407990⟩, step407991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267573 : Forces 13 101 13 [1,5,0,9,10,11,2,0,0,8,4,3] [] Required := by
  refine advance 5 7 ?_ step357219
  decide +kernel

theorem step179587 : Forces 13 101 12 [1,5,0,9,10,11,2,0,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step267573
  decide +kernel

theorem step407992 : Forces 13 101 15 [1,5,0,9,10,0,2,11,0,8,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step407993 : Forces 13 101 15 [1,5,14,9,10,0,2,11,0,8,4,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step407994 : Forces 13 101 15 [1,5,0,9,10,14,2,11,0,8,4,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step445069 : Forces 13 101 17 [1,5,0,9,10,0,2,11,14,8,4,3] [16] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step445070 : Forces 13 101 17 [1,5,16,9,10,0,2,11,14,8,4,3] [] Required := by
  refine collision 0 3 8 10 22 ?_
  decide +kernel

theorem step445071 : Forces 13 101 17 [1,5,0,9,10,16,2,11,14,8,4,3] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step433790 : Forces 13 101 16 [1,5,0,9,10,0,2,11,14,8,4,3] [] Required := by
  refine splitGap ?_ step445069 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445070⟩, True.intro⟩, True.intro⟩, step445071⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407995 : Forces 13 101 15 [1,5,0,9,10,0,2,11,14,8,4,3] [] Required := by
  refine advance 9 12 ?_ step433790
  decide +kernel

theorem step357220 : Forces 13 101 14 [1,5,0,9,10,0,2,11,0,8,4,3] [] Required := by
  refine splitGap ?_ step407992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407993⟩, True.intro⟩, True.intro⟩, step407994⟩, True.intro⟩, True.intro⟩, step407995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267574 : Forces 13 101 13 [1,5,0,9,10,0,2,11,0,8,4,3] [] Required := by
  refine advance 6 8 ?_ step357220
  decide +kernel

theorem step179588 : Forces 13 101 12 [1,5,0,9,10,0,2,11,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step267574
  decide +kernel

theorem step179589 : Forces 13 101 12 [1,5,0,9,10,0,2,0,11,8,4,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step111886 : Forces 13 101 11 [1,5,0,9,10,0,2,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step179585 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179586⟩, True.intro⟩, True.intro⟩, step179587⟩, True.intro⟩, step179588⟩, step179589⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111887 : Forces 13 101 11 [1,5,0,9,0,10,2,0,0,8,4,3] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step111888 : Forces 13 101 11 [1,5,0,9,0,0,2,10,0,8,4,3] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step179590 : Forces 13 101 12 [1,5,0,9,0,0,2,0,10,8,4,3] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step179591 : Forces 13 101 12 [1,5,11,9,0,0,2,0,10,8,4,3] [] Required := by
  refine collision 1 4 8 12 25 ?_
  decide +kernel

theorem step357221 : Forces 13 101 14 [1,5,0,9,11,0,2,0,10,8,4,3] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step357222 : Forces 13 101 14 [1,5,13,9,11,0,2,0,10,8,4,3] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step357223 : Forces 13 101 14 [1,5,0,9,11,13,2,0,10,8,4,3] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step357224 : Forces 13 101 14 [1,5,0,9,11,0,2,13,10,8,4,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step267575 : Forces 13 101 13 [1,5,0,9,11,0,2,0,10,8,4,3] [] Required := by
  refine splitGap ?_ step357221 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step357222⟩, True.intro⟩, True.intro⟩, step357223⟩, True.intro⟩, step357224⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step179592 : Forces 13 101 12 [1,5,0,9,11,0,2,0,10,8,4,3] [] Required := by
  refine advance 9 11 ?_ step267575
  decide +kernel

theorem step179593 : Forces 13 101 12 [1,5,0,9,0,11,2,0,10,8,4,3] [] Required := by
  refine priced 10002 [(1429,p 0x264a0e21061e294824418820c2),(1428,p 0x890838529418c6),(2857,p 0x294a)] ?_
  decide +kernel

theorem step179594 : Forces 13 101 12 [1,5,0,9,0,0,2,11,10,8,4,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step111889 : Forces 13 101 11 [1,5,0,9,0,0,2,0,10,8,4,3] [] Required := by
  refine splitGap ?_ step179590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179591⟩, True.intro⟩, step179592⟩, step179593⟩, True.intro⟩, step179594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59445 : Forces 13 101 10 [1,5,0,9,0,0,2,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step111884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111885⟩, True.intro⟩, step111886⟩, step111887⟩, True.intro⟩, step111888⟩, step111889⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111890 : Forces 13 101 11 [1,5,0,0,9,0,2,0,0,8,4,3] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step111891 : Forces 13 101 11 [1,5,10,0,9,0,2,0,0,8,4,3] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step179595 : Forces 13 101 12 [1,5,0,10,9,0,2,0,0,8,4,3] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step179596 : Forces 13 101 12 [1,5,11,10,9,0,2,0,0,8,4,3] [] Required := by
  refine priced 2 [(1,p 0x1344841c398c)] ?_
  decide +kernel

theorem step179597 : Forces 13 101 12 [1,5,0,10,9,11,2,0,0,8,4,3] [] Required := by
  refine priced 4 [(1,p 0xaa2420e1c318818c2),(1,p 0x1344841c18c6),(1,p 0x4a52)] ?_
  decide +kernel

theorem step407996 : Forces 13 101 15 [1,5,0,10,9,0,2,11,0,8,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step407997 : Forces 13 101 15 [1,5,14,10,9,0,2,11,0,8,4,3] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step407998 : Forces 13 101 15 [1,5,0,10,9,14,2,11,0,8,4,3] [] Required := by
  refine priced 1 [(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step445072 : Forces 13 101 17 [1,5,0,10,9,0,2,11,14,8,4,3] [16] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step445073 : Forces 13 101 17 [1,5,16,10,9,0,2,11,14,8,4,3] [] Required := by
  refine collision 2 4 8 11 26 ?_
  decide +kernel

theorem step445074 : Forces 13 101 17 [1,5,0,10,9,16,2,11,14,8,4,3] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step433791 : Forces 13 101 16 [1,5,0,10,9,0,2,11,14,8,4,3] [] Required := by
  refine splitGap ?_ step445072 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step445073⟩, True.intro⟩, True.intro⟩, step445074⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step407999 : Forces 13 101 15 [1,5,0,10,9,0,2,11,14,8,4,3] [] Required := by
  refine advance 9 12 ?_ step433791
  decide +kernel

theorem step357225 : Forces 13 101 14 [1,5,0,10,9,0,2,11,0,8,4,3] [] Required := by
  refine splitGap ?_ step407996 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step407997⟩, True.intro⟩, True.intro⟩, step407998⟩, True.intro⟩, True.intro⟩, step407999⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step267576 : Forces 13 101 13 [1,5,0,10,9,0,2,11,0,8,4,3] [] Required := by
  refine advance 6 8 ?_ step357225
  decide +kernel

theorem step179598 : Forces 13 101 12 [1,5,0,10,9,0,2,11,0,8,4,3] [] Required := by
  refine advance 9 11 ?_ step267576
  decide +kernel

theorem step179599 : Forces 13 101 12 [1,5,0,10,9,0,2,0,11,8,4,3] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step111892 : Forces 13 101 11 [1,5,0,10,9,0,2,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step179595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step179596⟩, True.intro⟩, True.intro⟩, step179597⟩, True.intro⟩, step179598⟩, step179599⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step111893 : Forces 13 101 11 [1,5,0,0,9,10,2,0,0,8,4,3] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step111894 : Forces 13 101 11 [1,5,0,0,9,0,2,10,0,8,4,3] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step111895 : Forces 13 101 11 [1,5,0,0,9,0,2,0,10,8,4,3] [] Required := by
  refine priced 4 [(1,p 0x4c941c78e628b24318818c2)] ?_
  decide +kernel

theorem step59446 : Forces 13 101 10 [1,5,0,0,9,0,2,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step111890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step111891⟩, step111892⟩, True.intro⟩, step111893⟩, True.intro⟩, step111894⟩, step111895⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step59447 : Forces 13 101 10 [1,5,0,0,0,9,2,0,0,8,4,3] [] Required := by
  refine priced 2 [(1,p 0x1344841c59218c6),(1,p 0x94a459218c6)] ?_
  decide +kernel

theorem step59448 : Forces 13 101 10 [1,5,0,0,0,0,2,9,0,8,4,3] [] Required := by
  refine priced 9999 [(588,p 0x19312818939344f2c518828c2),(1177,p 0x12948f2c91c318818c2),(1176,p 0x25291e59218c6),(1765,p 0x162108)] ?_
  decide +kernel

theorem step59449 : Forces 13 101 10 [1,5,0,0,0,0,2,0,9,8,4,3] [] Required := by
  refine priced 4 [(1,p 0x992838f3cb24318818c2)] ?_
  decide +kernel

theorem step27572 : Forces 13 101 9 [1,5,0,0,0,0,2,0,0,8,4,3] [] Required := by
  refine splitGap ?_ step59443 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step59444⟩, step59445⟩, step59446⟩, step59447⟩, True.intro⟩, step59448⟩, step59449⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
