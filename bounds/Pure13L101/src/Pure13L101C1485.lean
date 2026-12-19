import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step40887 : Forces 13 101 9 [1,4,7,0,0,0,0,6,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a278a41852082902),(1,p 0xc98b51925282689e68841842082102),(1,p 0xc98b51325282279a2908)] ?_
  decide +kernel

theorem step40888 : Forces 13 101 9 [1,4,7,8,0,0,0,6,0,3,0,2] [] Required := by
  refine priced 40 [(1,p 0x64c5a8c98941554f18a40c51852882942),(2,p 0x64c5a8c9494154cf18a40a51852882942),(5,p 0xc98b51325282279a2948)] ?_
  decide +kernel

theorem step84992 : Forces 13 101 10 [1,4,7,0,8,0,0,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831478a41852082902),(1,p 0x64c5a8c92941344731468841842082102),(1,p 0x64c5a899294113c63142908)] ?_
  decide +kernel

theorem step84993 : Forces 13 101 10 [1,4,7,9,8,0,0,6,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step146205 : Forces 13 101 11 [1,4,7,0,8,9,0,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step146206 : Forces 13 101 11 [1,4,7,10,8,9,0,6,0,3,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step387183 : Forces 13 101 14 [1,4,7,0,8,9,10,6,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step387184 : Forces 13 101 14 [1,4,7,13,8,9,10,6,0,3,0,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step387185 : Forces 13 101 14 [1,4,7,0,8,9,10,6,13,3,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step387186 : Forces 13 101 14 [1,4,7,0,8,9,10,6,0,3,13,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step318148 : Forces 13 101 13 [1,4,7,0,8,9,10,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step387183 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387184⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387185⟩, True.intro⟩, step387186⟩, True.intro⟩
  decide +kernel

theorem step224826 : Forces 13 101 12 [1,4,7,0,8,9,10,6,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step318148
  decide +kernel

theorem step146207 : Forces 13 101 11 [1,4,7,0,8,9,10,6,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step224826
  decide +kernel

theorem step146208 : Forces 13 101 11 [1,4,7,0,8,9,0,6,10,3,0,2] [] Required := by
  refine priced 40 [(3,p 0x19316a18b48c5a0a92730839468c41862083102),(4,p 0x3262d44473982108),(1,p 0x39ce)] ?_
  decide +kernel

theorem step146209 : Forces 13 101 11 [1,4,7,0,8,9,0,6,0,3,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step84994 : Forces 13 101 10 [1,4,7,0,8,9,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146206⟩, True.intro⟩, True.intro⟩, step146207⟩, True.intro⟩, step146208⟩, True.intro⟩, step146209⟩, True.intro⟩
  decide +kernel

theorem step146210 : Forces 13 101 11 [1,4,7,0,8,0,9,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step146211 : Forces 13 101 11 [1,4,7,10,8,0,9,6,0,3,0,2] [] Required := by
  refine priced 10002 [(833,p 0x19316a2e5250292722418a),(834,p 0x19316a2a5250252722418a)] ?_
  decide +kernel

theorem step387187 : Forces 13 101 14 [1,4,7,0,8,10,9,6,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step387188 : Forces 13 101 14 [1,4,7,13,8,10,9,6,0,3,0,2] [] Required := by
  refine collision 0 4 5 8 25 ?_
  decide +kernel

theorem step387189 : Forces 13 101 14 [1,4,7,0,8,10,9,6,13,3,0,2] [] Required := by
  refine collision 5 7 7 9 19 ?_
  decide +kernel

theorem step387190 : Forces 13 101 14 [1,4,7,0,8,10,9,6,0,3,13,2] [] Required := by
  refine collision 6 8 10 12 15 ?_
  decide +kernel

theorem step318149 : Forces 13 101 13 [1,4,7,0,8,10,9,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step387187 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387188⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387189⟩, True.intro⟩, step387190⟩, True.intro⟩
  decide +kernel

theorem step224827 : Forces 13 101 12 [1,4,7,0,8,10,9,6,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step318149
  decide +kernel

theorem step146212 : Forces 13 101 11 [1,4,7,0,8,10,9,6,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step224827
  decide +kernel

theorem step146213 : Forces 13 101 11 [1,4,7,0,8,0,9,6,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step146214 : Forces 13 101 11 [1,4,7,0,8,0,9,6,0,3,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step84995 : Forces 13 101 10 [1,4,7,0,8,0,9,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146210 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146211⟩, True.intro⟩, step146212⟩, True.intro⟩, True.intro⟩, step146213⟩, True.intro⟩, step146214⟩, True.intro⟩
  decide +kernel

theorem step84996 : Forces 13 101 10 [1,4,7,0,8,0,0,6,9,3,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step84997 : Forces 13 101 10 [1,4,7,0,8,0,0,6,0,3,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step40889 : Forces 13 101 9 [1,4,7,0,8,0,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step84992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84993⟩, True.intro⟩, step84994⟩, step84995⟩, True.intro⟩, step84996⟩, True.intro⟩, step84997⟩, True.intro⟩
  decide +kernel

theorem step84998 : Forces 13 101 10 [1,4,7,0,0,8,0,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step84999 : Forces 13 101 10 [1,4,7,9,0,8,0,6,0,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d454a4a0990730f18a40c51852882942),(750,p 0x64c5a8a94941320e61a2948),(416,p 0x64c5a8a94941120e61a2948),(334,p 0x64c5a8a9494111ce61a2948),(250,p 0x64c5a899294111ce61a2948),(333,p 0x19316a264a501ce71a2948)] ?_
  decide +kernel

theorem step146215 : Forces 13 101 11 [1,4,7,0,9,8,0,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step146216 : Forces 13 101 11 [1,4,7,10,9,8,0,6,0,3,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step387191 : Forces 13 101 14 [1,4,7,0,9,8,10,6,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step387192 : Forces 13 101 14 [1,4,7,13,9,8,10,6,0,3,0,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step387193 : Forces 13 101 14 [1,4,7,0,9,8,10,6,13,3,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step387194 : Forces 13 101 14 [1,4,7,0,9,8,10,6,0,3,13,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step318150 : Forces 13 101 13 [1,4,7,0,9,8,10,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step387191 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387192⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387193⟩, True.intro⟩, step387194⟩, True.intro⟩
  decide +kernel

theorem step224828 : Forces 13 101 12 [1,4,7,0,9,8,10,6,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step318150
  decide +kernel

theorem step146217 : Forces 13 101 11 [1,4,7,0,9,8,10,6,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step224828
  decide +kernel

theorem step146218 : Forces 13 101 11 [1,4,7,0,9,8,0,6,10,3,0,2] [] Required := by
  refine priced 40 [(3,p 0x19316a18b48c5a0a92730839468c41862083102),(4,p 0x3262d44473982108),(1,p 0x39ce)] ?_
  decide +kernel

theorem step146219 : Forces 13 101 11 [1,4,7,0,9,8,0,6,0,3,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step85000 : Forces 13 101 10 [1,4,7,0,9,8,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146215 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146216⟩, True.intro⟩, True.intro⟩, step146217⟩, True.intro⟩, step146218⟩, True.intro⟩, step146219⟩, True.intro⟩
  decide +kernel

theorem step85001 : Forces 13 101 10 [1,4,7,0,0,8,9,6,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b51529281e58841842082102),(1,p 0x3262d454a4a07962106)] ?_
  decide +kernel

theorem step85002 : Forces 13 101 10 [1,4,7,0,0,8,0,6,9,3,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step85003 : Forces 13 101 10 [1,4,7,0,0,8,0,6,0,3,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step40890 : Forces 13 101 9 [1,4,7,0,0,8,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step84998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step84999⟩, step85000⟩, True.intro⟩, step85001⟩, True.intro⟩, step85002⟩, True.intro⟩, step85003⟩, True.intro⟩
  decide +kernel

theorem step85004 : Forces 13 101 10 [1,4,7,0,0,0,8,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a278a41852082902),(1,p 0x64c5a8c92940949c89e68841842082102),(1,p 0x3262d44c94a079a2908)] ?_
  decide +kernel

theorem step85005 : Forces 13 101 10 [1,4,7,9,0,0,8,6,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b51529281493913c52902946),(1,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step146220 : Forces 13 101 11 [1,4,7,0,9,0,8,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831478a41852082902),(1,p 0x3262d46494a04a4e44731468841842082102),(1,p 0x19316a264a503c63142908)] ?_
  decide +kernel

theorem step146221 : Forces 13 101 11 [1,4,7,10,9,0,8,6,0,3,0,2] [] Required := by
  refine priced 10002 [(833,p 0x19316a2e5250292722418a),(834,p 0x19316a2a5250252722418a)] ?_
  decide +kernel

theorem step387195 : Forces 13 101 14 [1,4,7,0,9,10,8,6,0,3,0,2] [13] Required := by
  refine priced 18 [(1,p 0xc98b519312812938949878a41852082902),(1,p 0x64c5a8c92940949c68841842082102),(1,p 0x3262d44c94a02908)] ?_
  decide +kernel

theorem step387196 : Forces 13 101 14 [1,4,7,13,9,10,8,6,0,3,0,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step387197 : Forces 13 101 14 [1,4,7,0,9,10,8,6,13,3,0,2] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step387198 : Forces 13 101 14 [1,4,7,0,9,10,8,6,0,3,13,2] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step318151 : Forces 13 101 13 [1,4,7,0,9,10,8,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step387195 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step387196⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387197⟩, True.intro⟩, step387198⟩, True.intro⟩
  decide +kernel

theorem step224829 : Forces 13 101 12 [1,4,7,0,9,10,8,6,0,3,0,2] [] Required := by
  refine advance 0 3 ?_ step318151
  decide +kernel

theorem step146222 : Forces 13 101 11 [1,4,7,0,9,10,8,6,0,3,0,2] [] Required := by
  refine advance 1 3 ?_ step224829
  decide +kernel

theorem step146223 : Forces 13 101 11 [1,4,7,0,9,0,8,6,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d04c831478a41852082902),(1,p 0x64c5a862d244731468841842082102),(1,p 0x3262d43c63142908)] ?_
  decide +kernel

theorem step146224 : Forces 13 101 11 [1,4,7,0,9,0,8,6,0,3,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step85006 : Forces 13 101 10 [1,4,7,0,9,0,8,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step146221⟩, True.intro⟩, step146222⟩, True.intro⟩, True.intro⟩, step146223⟩, True.intro⟩, step146224⟩, True.intro⟩
  decide +kernel

theorem step85007 : Forces 13 101 10 [1,4,7,0,0,9,8,6,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0xc98b51529281e58841842082102),(1,p 0x3262d454a4a07962106)] ?_
  decide +kernel

theorem step85008 : Forces 13 101 10 [1,4,7,0,0,0,8,6,9,3,0,2] [] Required := by
  refine collision 0 3 8 10 12 ?_
  decide +kernel

theorem step85009 : Forces 13 101 10 [1,4,7,0,0,0,8,6,0,3,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step40891 : Forces 13 101 9 [1,4,7,0,0,0,8,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step85004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step85005⟩, step85006⟩, step85007⟩, True.intro⟩, True.intro⟩, step85008⟩, True.intro⟩, step85009⟩, True.intro⟩
  decide +kernel

theorem step40892 : Forces 13 101 9 [1,4,7,0,0,0,0,6,8,3,0,2] [] Required := by
  refine collision 1 3 8 10 11 ?_
  decide +kernel

theorem step40893 : Forces 13 101 9 [1,4,7,0,0,0,0,6,0,3,8,2] [] Required := by
  refine collision 1 3 9 11 11 ?_
  decide +kernel

theorem step18403 : Forces 13 101 8 [1,4,7,0,0,0,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step40887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step40888⟩, step40889⟩, step40890⟩, step40891⟩, True.intro⟩, step40892⟩, True.intro⟩, step40893⟩, True.intro⟩
  decide +kernel

theorem step40894 : Forces 13 101 9 [1,4,0,7,0,0,0,6,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step40895 : Forces 13 101 9 [1,4,8,7,0,0,0,6,0,3,0,2] [] Required := by
  refine priced 10001 [(769,p 0x64c5a8b94941344d18a40a51852882942),(257,p 0xc98b51529282689a2948),(769,p 0xc98b51529282289a2948),(513,p 0xc98b51325282279a2948),(256,p 0x1e318c)] ?_
  decide +kernel

theorem step85010 : Forces 13 101 10 [1,4,0,7,8,0,0,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c831439882c518828c2),(1,p 0x64c5a8c929413447314318824418820c2),(1,p 0x3262d44c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step85011 : Forces 13 101 10 [1,4,9,7,8,0,0,6,0,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a8c9894134c83143988),(1,p 0x64c5a8c9294134473143188),(1,p 0x3262d44c94a089e318a)] ?_
  decide +kernel

theorem step146225 : Forces 13 101 11 [1,4,0,7,8,9,0,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step146226 : Forces 13 101 11 [1,4,10,7,8,9,0,6,0,3,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step224830 : Forces 13 101 12 [1,4,0,7,8,9,10,6,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224831 : Forces 13 101 12 [1,4,11,7,8,9,10,6,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step224832 : Forces 13 101 12 [1,4,0,7,8,9,10,6,11,3,0,2] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step224833 : Forces 13 101 12 [1,4,0,7,8,9,10,6,0,3,11,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step146227 : Forces 13 101 11 [1,4,0,7,8,9,10,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step224830 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224831⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224832⟩, True.intro⟩, step224833⟩, True.intro⟩
  decide +kernel

theorem step146228 : Forces 13 101 11 [1,4,0,7,8,9,0,6,10,3,0,2] [] Required := by
  refine priced 10000 [(882,p 0x19316a18b48c5a0a92730839439c834518828c2),(294,p 0x3262d431692239cc24318818c2),(295,p 0x64c5a839ce)] ?_
  decide +kernel

theorem step146229 : Forces 13 101 11 [1,4,0,7,8,9,0,6,0,3,10,2] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step85012 : Forces 13 101 10 [1,4,0,7,8,9,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146225 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146227⟩, True.intro⟩, step146228⟩, True.intro⟩, step146229⟩, True.intro⟩
  decide +kernel

theorem step85013 : Forces 13 101 10 [1,4,0,7,8,0,9,6,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step85014 : Forces 13 101 10 [1,4,0,7,8,0,0,6,9,3,0,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step146230 : Forces 13 101 11 [1,4,0,7,8,0,0,6,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step146231 : Forces 13 101 11 [1,4,10,7,8,0,0,6,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step387199 : Forces 13 101 14 [1,4,0,7,8,10,0,6,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step387200 : Forces 13 101 14 [1,4,13,7,8,10,0,6,0,3,9,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step448150 : Forces 13 101 17 [1,4,0,7,8,10,13,6,0,3,9,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448151 : Forces 13 101 17 [1,4,16,7,8,10,13,6,0,3,9,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step448152 : Forces 13 101 17 [1,4,0,7,8,10,13,6,16,3,9,2] [] Required := by
  refine collision 6 8 8 10 19 ?_
  decide +kernel

theorem step441074 : Forces 13 101 16 [1,4,0,7,8,10,13,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step448150 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448152⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423925 : Forces 13 101 15 [1,4,0,7,8,10,13,6,0,3,9,2] [] Required := by
  refine advance 3 5 ?_ step441074
  decide +kernel

theorem step387201 : Forces 13 101 14 [1,4,0,7,8,10,13,6,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423925
  decide +kernel

theorem step387202 : Forces 13 101 14 [1,4,0,7,8,10,0,6,13,3,9,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step318152 : Forces 13 101 13 [1,4,0,7,8,10,0,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step387199 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387200⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387201⟩, True.intro⟩, step387202⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224834 : Forces 13 101 12 [1,4,0,7,8,10,0,6,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318152
  decide +kernel

theorem step146232 : Forces 13 101 11 [1,4,0,7,8,10,0,6,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224834
  decide +kernel

theorem step387203 : Forces 13 101 14 [1,4,0,7,8,0,10,6,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step387204 : Forces 13 101 14 [1,4,13,7,8,0,10,6,0,3,9,2] [] Required := by
  refine priced 10 [(1,p 0x64c4a0524e4483143988),(2,p 0x318c)] ?_
  decide +kernel

theorem step450230 : Forces 13 101 18 [1,4,0,7,8,13,10,6,0,3,9,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450231 : Forces 13 101 18 [1,4,17,7,8,13,10,6,0,3,9,2] [] Required := by
  refine collision 0 4 5 8 29 ?_
  decide +kernel

theorem step450232 : Forces 13 101 18 [1,4,0,7,8,13,10,6,17,3,9,2] [] Required := by
  refine collision 4 7 8 12 31 ?_
  decide +kernel

theorem step448153 : Forces 13 101 17 [1,4,0,7,8,13,10,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step450230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450231⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450232⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441075 : Forces 13 101 16 [1,4,0,7,8,13,10,6,0,3,9,2] [] Required := by
  refine advance 6 8 ?_ step448153
  decide +kernel

theorem step423926 : Forces 13 101 15 [1,4,0,7,8,13,10,6,0,3,9,2] [] Required := by
  refine advance 3 5 ?_ step441075
  decide +kernel

theorem step387205 : Forces 13 101 14 [1,4,0,7,8,13,10,6,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423926
  decide +kernel

theorem step387206 : Forces 13 101 14 [1,4,0,7,8,0,10,6,13,3,9,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step318153 : Forces 13 101 13 [1,4,0,7,8,0,10,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step387203 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387204⟩, True.intro⟩, True.intro⟩, step387205⟩, True.intro⟩, True.intro⟩, step387206⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224835 : Forces 13 101 12 [1,4,0,7,8,0,10,6,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318153
  decide +kernel

theorem step146233 : Forces 13 101 11 [1,4,0,7,8,0,10,6,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224835
  decide +kernel

theorem step146234 : Forces 13 101 11 [1,4,0,7,8,0,0,6,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x134c831439882c518828c2),(1,p 0x13447314318824418820c2),(1,p 0x89e318a1c318818c2)] ?_
  decide +kernel

theorem step85015 : Forces 13 101 10 [1,4,0,7,8,0,0,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step146230 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146231⟩, True.intro⟩, True.intro⟩, step146232⟩, step146233⟩, True.intro⟩, step146234⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40896 : Forces 13 101 9 [1,4,0,7,8,0,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step85010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85011⟩, True.intro⟩, True.intro⟩, step85012⟩, step85013⟩, True.intro⟩, step85014⟩, True.intro⟩, step85015⟩, True.intro⟩
  decide +kernel

theorem step85016 : Forces 13 101 10 [1,4,0,7,0,8,0,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step85017 : Forces 13 101 10 [1,4,9,7,0,8,0,6,0,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d454a4a0990730f18a40c51852882942),(750,p 0x64c5a8a94941320e61a2948),(416,p 0x64c5a8a94941120e61a2948),(334,p 0x64c5a8a9494111ce61a2948),(250,p 0x64c5a899294111ce61a2948),(333,p 0x19316a264a501ce71a2948)] ?_
  decide +kernel

theorem step146235 : Forces 13 101 11 [1,4,0,7,9,8,0,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step146236 : Forces 13 101 11 [1,4,10,7,9,8,0,6,0,3,0,2] [] Required := by
  refine collision 2 4 4 6 17 ?_
  decide +kernel

theorem step146237 : Forces 13 101 11 [1,4,0,7,9,8,10,6,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step146238 : Forces 13 101 11 [1,4,0,7,9,8,0,6,10,3,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step224836 : Forces 13 101 12 [1,4,0,7,9,8,0,6,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step224837 : Forces 13 101 12 [1,4,11,7,9,8,0,6,0,3,10,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step224838 : Forces 13 101 12 [1,4,0,7,9,8,11,6,0,3,10,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step224839 : Forces 13 101 12 [1,4,0,7,9,8,0,6,11,3,10,2] [] Required := by
  refine collision 3 6 8 11 24 ?_
  decide +kernel

theorem step146239 : Forces 13 101 11 [1,4,0,7,9,8,0,6,0,3,10,2] [] Required := by
  refine splitGap ?_ step224836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224837⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224838⟩, True.intro⟩, step224839⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85018 : Forces 13 101 10 [1,4,0,7,9,8,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146235 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146236⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146237⟩, True.intro⟩, step146238⟩, True.intro⟩, step146239⟩, True.intro⟩
  decide +kernel

theorem step146240 : Forces 13 101 11 [1,4,0,7,0,8,9,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146241 : Forces 13 101 11 [1,4,10,7,0,8,9,6,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step146242 : Forces 13 101 11 [1,4,0,7,10,8,9,6,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step146243 : Forces 13 101 11 [1,4,0,7,0,8,9,6,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step146244 : Forces 13 101 11 [1,4,0,7,0,8,9,6,0,3,10,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step85019 : Forces 13 101 10 [1,4,0,7,0,8,9,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146241⟩, True.intro⟩, step146242⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146243⟩, True.intro⟩, step146244⟩, True.intro⟩
  decide +kernel

theorem step85020 : Forces 13 101 10 [1,4,0,7,0,8,0,6,9,3,0,2] [] Required := by
  refine priced 10002 [(417,p 0x3262d4316918b41528e622394834518828c2),(729,p 0x3262d4316918b41520e61e31482c418820c2),(104,p 0x3262d4316918b4111ce61a31482c418820c2)] ?_
  decide +kernel

theorem step146245 : Forces 13 101 11 [1,4,0,7,0,8,0,6,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step146246 : Forces 13 101 11 [1,4,10,7,0,8,0,6,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step387207 : Forces 13 101 14 [1,4,0,7,10,8,0,6,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step387208 : Forces 13 101 14 [1,4,13,7,10,8,0,6,0,3,9,2] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step441076 : Forces 13 101 16 [1,4,0,7,10,8,13,6,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441077 : Forces 13 101 16 [1,4,15,7,10,8,13,6,0,3,9,2] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step441078 : Forces 13 101 16 [1,4,0,7,10,8,13,6,15,3,9,2] [] Required := by
  refine collision 5 8 8 11 27 ?_
  decide +kernel

theorem step423927 : Forces 13 101 15 [1,4,0,7,10,8,13,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step441076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441077⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441078⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387209 : Forces 13 101 14 [1,4,0,7,10,8,13,6,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423927
  decide +kernel

theorem step387210 : Forces 13 101 14 [1,4,0,7,10,8,0,6,13,3,9,2] [] Required := by
  refine collision 3 6 8 11 25 ?_
  decide +kernel

theorem step318154 : Forces 13 101 13 [1,4,0,7,10,8,0,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step387207 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387208⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387209⟩, True.intro⟩, step387210⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224840 : Forces 13 101 12 [1,4,0,7,10,8,0,6,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318154
  decide +kernel

theorem step146247 : Forces 13 101 11 [1,4,0,7,10,8,0,6,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224840
  decide +kernel

theorem step387211 : Forces 13 101 14 [1,4,0,7,0,8,10,6,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step387212 : Forces 13 101 14 [1,4,13,7,0,8,10,6,0,3,9,2] [] Required := by
  refine collision 1 4 5 8 24 ?_
  decide +kernel

theorem step441079 : Forces 13 101 16 [1,4,0,7,13,8,10,6,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441080 : Forces 13 101 16 [1,4,15,7,13,8,10,6,0,3,9,2] [] Required := by
  refine collision 0 3 3 5 20 ?_
  decide +kernel

theorem step441081 : Forces 13 101 16 [1,4,0,7,13,8,10,6,15,3,9,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step423928 : Forces 13 101 15 [1,4,0,7,13,8,10,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step441079 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441080⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441081⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step387213 : Forces 13 101 14 [1,4,0,7,13,8,10,6,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step423928
  decide +kernel

theorem step387214 : Forces 13 101 14 [1,4,0,7,0,8,10,6,13,3,9,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step318155 : Forces 13 101 13 [1,4,0,7,0,8,10,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step387211 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step387212⟩, True.intro⟩, step387213⟩, True.intro⟩, True.intro⟩, True.intro⟩, step387214⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step224841 : Forces 13 101 12 [1,4,0,7,0,8,10,6,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step318155
  decide +kernel

theorem step146248 : Forces 13 101 11 [1,4,0,7,0,8,10,6,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step224841
  decide +kernel

theorem step146249 : Forces 13 101 11 [1,4,0,7,0,8,0,6,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step85021 : Forces 13 101 10 [1,4,0,7,0,8,0,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step146245 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146246⟩, True.intro⟩, step146247⟩, True.intro⟩, step146248⟩, True.intro⟩, step146249⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step40897 : Forces 13 101 9 [1,4,0,7,0,8,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step85016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85017⟩, True.intro⟩, step85018⟩, True.intro⟩, step85019⟩, True.intro⟩, step85020⟩, True.intro⟩, step85021⟩, True.intro⟩
  decide +kernel

theorem step85022 : Forces 13 101 10 [1,4,0,7,0,0,8,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step85023 : Forces 13 101 10 [1,4,9,7,0,0,8,6,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step146250 : Forces 13 101 11 [1,4,0,7,9,0,8,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e4c831439882c518828c2),(1,p 0x3262d46494a04a4e447314318824418820c2),(1,p 0xc98b51325281e318a1c318818c2)] ?_
  decide +kernel

theorem step146251 : Forces 13 101 11 [1,4,10,7,9,0,8,6,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step224842 : Forces 13 101 12 [1,4,0,7,9,10,8,6,0,3,0,2] [11] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c2c518828c2),(1,p 0x3262d46494a04a4e24418820c2),(1,p 0x19316a264a501c318818c2)] ?_
  decide +kernel

theorem step224843 : Forces 13 101 12 [1,4,11,7,9,10,8,6,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 18 ?_
  decide +kernel

theorem step224844 : Forces 13 101 12 [1,4,0,7,9,10,8,6,11,3,0,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step224845 : Forces 13 101 12 [1,4,0,7,9,10,8,6,0,3,11,2] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step146252 : Forces 13 101 11 [1,4,0,7,9,10,8,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step224842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224843⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224844⟩, True.intro⟩, step224845⟩, True.intro⟩
  decide +kernel

theorem step146253 : Forces 13 101 11 [1,4,0,7,9,0,8,6,10,3,0,2] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step224846 : Forces 13 101 12 [1,4,0,7,9,0,8,6,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step224847 : Forces 13 101 12 [1,4,11,7,9,0,8,6,0,3,10,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step450233 : Forces 13 101 18 [1,4,0,7,9,11,8,6,0,3,10,2] [17] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step450234 : Forces 13 101 18 [1,4,17,7,9,11,8,6,0,3,10,2] [] Required := by
  refine collision 1 4 4 7 28 ?_
  decide +kernel

theorem step450235 : Forces 13 101 18 [1,4,0,7,9,11,8,6,17,3,10,2] [] Required := by
  refine collision 4 6 8 10 20 ?_
  decide +kernel

theorem step448154 : Forces 13 101 17 [1,4,0,7,9,11,8,6,0,3,10,2] [] Required := by
  refine splitGap ?_ step450233 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step450234⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step450235⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step441082 : Forces 13 101 16 [1,4,0,7,9,11,8,6,0,3,10,2] [] Required := by
  refine advance 3 5 ?_ step448154
  decide +kernel

theorem step423929 : Forces 13 101 15 [1,4,0,7,9,11,8,6,0,3,10,2] [] Required := by
  refine advance 9 12 ?_ step441082
  decide +kernel

theorem step387215 : Forces 13 101 14 [1,4,0,7,9,11,8,6,0,3,10,2] [] Required := by
  refine advance 6 8 ?_ step423929
  decide +kernel

theorem step318156 : Forces 13 101 13 [1,4,0,7,9,11,8,6,0,3,10,2] [] Required := by
  refine advance 9 11 ?_ step387215
  decide +kernel

theorem step224848 : Forces 13 101 12 [1,4,0,7,9,11,8,6,0,3,10,2] [] Required := by
  refine advance 10 12 ?_ step318156
  decide +kernel

theorem step224849 : Forces 13 101 12 [1,4,0,7,9,0,8,6,11,3,10,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step146254 : Forces 13 101 11 [1,4,0,7,9,0,8,6,0,3,10,2] [] Required := by
  refine splitGap ?_ step224846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224847⟩, True.intro⟩, True.intro⟩, step224848⟩, True.intro⟩, True.intro⟩, step224849⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85024 : Forces 13 101 10 [1,4,0,7,9,0,8,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146250 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146251⟩, True.intro⟩, True.intro⟩, step146252⟩, True.intro⟩, True.intro⟩, step146253⟩, True.intro⟩, step146254⟩, True.intro⟩
  decide +kernel

theorem step146255 : Forces 13 101 11 [1,4,0,7,0,9,8,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step146256 : Forces 13 101 11 [1,4,10,7,0,9,8,6,0,3,0,2] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step146257 : Forces 13 101 11 [1,4,0,7,10,9,8,6,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step146258 : Forces 13 101 11 [1,4,0,7,0,9,8,6,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step224850 : Forces 13 101 12 [1,4,0,7,0,9,8,6,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step224851 : Forces 13 101 12 [1,4,11,7,0,9,8,6,0,3,10,2] [] Required := by
  refine collision 1 3 9 12 15 ?_
  decide +kernel

theorem step448155 : Forces 13 101 17 [1,4,0,7,11,9,8,6,0,3,10,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448156 : Forces 13 101 17 [1,4,16,7,11,9,8,6,0,3,10,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step448157 : Forces 13 101 17 [1,4,0,7,11,9,8,6,16,3,10,2] [] Required := by
  refine collision 3 7 7 11 35 ?_
  decide +kernel

theorem step441083 : Forces 13 101 16 [1,4,0,7,11,9,8,6,0,3,10,2] [] Required := by
  refine splitGap ?_ step448155 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448156⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448157⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423930 : Forces 13 101 15 [1,4,0,7,11,9,8,6,0,3,10,2] [] Required := by
  refine advance 9 12 ?_ step441083
  decide +kernel

theorem step387216 : Forces 13 101 14 [1,4,0,7,11,9,8,6,0,3,10,2] [] Required := by
  refine advance 6 8 ?_ step423930
  decide +kernel

theorem step318157 : Forces 13 101 13 [1,4,0,7,11,9,8,6,0,3,10,2] [] Required := by
  refine advance 9 11 ?_ step387216
  decide +kernel

theorem step224852 : Forces 13 101 12 [1,4,0,7,11,9,8,6,0,3,10,2] [] Required := by
  refine advance 10 12 ?_ step318157
  decide +kernel

theorem step224853 : Forces 13 101 12 [1,4,0,7,0,9,8,6,11,3,10,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step146259 : Forces 13 101 11 [1,4,0,7,0,9,8,6,0,3,10,2] [] Required := by
  refine splitGap ?_ step224850 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step224851⟩, True.intro⟩, step224852⟩, True.intro⟩, True.intro⟩, True.intro⟩, step224853⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step85025 : Forces 13 101 10 [1,4,0,7,0,9,8,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step146255 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step146256⟩, True.intro⟩, step146257⟩, True.intro⟩, True.intro⟩, True.intro⟩, step146258⟩, True.intro⟩, step146259⟩, True.intro⟩
  decide +kernel

theorem step85026 : Forces 13 101 10 [1,4,0,7,0,0,8,6,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step85027 : Forces 13 101 10 [1,4,0,7,0,0,8,6,0,3,9,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step40898 : Forces 13 101 9 [1,4,0,7,0,0,8,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step85022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85023⟩, True.intro⟩, step85024⟩, step85025⟩, True.intro⟩, True.intro⟩, step85026⟩, True.intro⟩, step85027⟩, True.intro⟩
  decide +kernel

theorem step40899 : Forces 13 101 9 [1,4,0,7,0,0,0,6,8,3,0,2] [] Required := by
  refine priced 10000 [(111,p 0x64c5a862d2316832aa641482c518828c2),(556,p 0x64c5a862d23168269a239482c518828c2),(222,p 0x64c5a862d231682689e314824418820c2),(222,p 0x3262d431692689e314824418820c2),(222,p 0x3262d431692279a314824418820c2)] ?_
  decide +kernel

theorem step85028 : Forces 13 101 10 [1,4,0,7,0,0,0,6,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x193128269a239482c518828c2),(1,p 0x1925282689e314824418820c2),(1,p 0x1325282279a29481c318818c2)] ?_
  decide +kernel

theorem step85029 : Forces 13 101 10 [1,4,9,7,0,0,0,6,0,3,8,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step318158 : Forces 13 101 13 [1,4,0,7,9,0,0,6,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc9894134c831439882c518828c2),(1,p 0xc929413447314318824418820c2),(1,p 0x4c94a089e318a1c318818c2)] ?_
  decide +kernel

theorem step318159 : Forces 13 101 13 [1,4,12,7,9,0,0,6,0,3,8,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step423931 : Forces 13 101 15 [1,4,0,7,9,12,0,6,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step423932 : Forces 13 101 15 [1,4,14,7,9,12,0,6,0,3,8,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step441084 : Forces 13 101 16 [1,4,0,7,9,12,14,6,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441085 : Forces 13 101 16 [1,4,15,7,9,12,14,6,0,3,8,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step441086 : Forces 13 101 16 [1,4,0,7,9,12,14,6,15,3,8,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step423933 : Forces 13 101 15 [1,4,0,7,9,12,14,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step441084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441085⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441086⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423934 : Forces 13 101 15 [1,4,0,7,9,12,0,6,14,3,8,2] [] Required := by
  refine priced 7 [(1,p 0x4c839839ca2c418820c2)] ?_
  decide +kernel

theorem step387217 : Forces 13 101 14 [1,4,0,7,9,12,0,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step423931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423932⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423933⟩, True.intro⟩, step423934⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318160 : Forces 13 101 13 [1,4,0,7,9,12,0,6,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387217
  decide +kernel

theorem step423935 : Forces 13 101 15 [1,4,0,7,9,0,12,6,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step423936 : Forces 13 101 15 [1,4,14,7,9,0,12,6,0,3,8,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step441087 : Forces 13 101 16 [1,4,0,7,9,14,12,6,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441088 : Forces 13 101 16 [1,4,15,7,9,14,12,6,0,3,8,2] [] Required := by
  refine collision 1 4 5 7 26 ?_
  decide +kernel

theorem step441089 : Forces 13 101 16 [1,4,0,7,9,14,12,6,15,3,8,2] [] Required := by
  refine collision 5 7 8 11 26 ?_
  decide +kernel

theorem step423937 : Forces 13 101 15 [1,4,0,7,9,14,12,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step441087 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441088⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441089⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423938 : Forces 13 101 15 [1,4,0,7,9,0,12,6,14,3,8,2] [] Required := by
  refine priced 9 [(1,p 0x44831431882c518828c2),(2,p 0x318c)] ?_
  decide +kernel

theorem step387218 : Forces 13 101 14 [1,4,0,7,9,0,12,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step423935 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423936⟩, True.intro⟩, True.intro⟩, step423937⟩, True.intro⟩, True.intro⟩, step423938⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318161 : Forces 13 101 13 [1,4,0,7,9,0,12,6,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387218
  decide +kernel

theorem step318162 : Forces 13 101 13 [1,4,0,7,9,0,0,6,12,3,8,2] [] Required := by
  refine priced 9 [(1,p 0x154c831431882c518828c2)] ?_
  decide +kernel

theorem step224854 : Forces 13 101 12 [1,4,0,7,9,0,0,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step318158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318159⟩, True.intro⟩, True.intro⟩, step318160⟩, step318161⟩, True.intro⟩, step318162⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146260 : Forces 13 101 11 [1,4,0,7,9,0,0,6,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step224854
  decide +kernel

theorem step85030 : Forces 13 101 10 [1,4,0,7,9,0,0,6,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step146260
  decide +kernel

theorem step318163 : Forces 13 101 13 [1,4,0,7,0,9,0,6,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step318164 : Forces 13 101 13 [1,4,12,7,0,9,0,6,0,3,8,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61a3148),(3333,p 0x739c294a)] ?_
  decide +kernel

theorem step423939 : Forces 13 101 15 [1,4,0,7,12,9,0,6,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step423940 : Forces 13 101 15 [1,4,14,7,12,9,0,6,0,3,8,2] [] Required := by
  refine collision 2 4 4 6 21 ?_
  decide +kernel

theorem step441090 : Forces 13 101 16 [1,4,0,7,12,9,14,6,0,3,8,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step441091 : Forces 13 101 16 [1,4,15,7,12,9,14,6,0,3,8,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step441092 : Forces 13 101 16 [1,4,0,7,12,9,14,6,15,3,8,2] [] Required := by
  refine collision 3 6 8 12 28 ?_
  decide +kernel

theorem step423941 : Forces 13 101 15 [1,4,0,7,12,9,14,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step441090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step441091⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step441092⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423942 : Forces 13 101 15 [1,4,0,7,12,9,0,6,14,3,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x44839839ca24418820c2),(1666,p 0x39ce)] ?_
  decide +kernel

theorem step387219 : Forces 13 101 14 [1,4,0,7,12,9,0,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step423939 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423940⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423941⟩, True.intro⟩, step423942⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318165 : Forces 13 101 13 [1,4,0,7,12,9,0,6,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387219
  decide +kernel

theorem step423943 : Forces 13 101 15 [1,4,0,7,0,9,12,6,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step423944 : Forces 13 101 15 [1,4,14,7,0,9,12,6,0,3,8,2] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step423945 : Forces 13 101 15 [1,4,0,7,14,9,12,6,0,3,8,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step423946 : Forces 13 101 15 [1,4,0,7,0,9,12,6,14,3,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step387220 : Forces 13 101 14 [1,4,0,7,0,9,12,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step423943 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423944⟩, True.intro⟩, step423945⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423946⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318166 : Forces 13 101 13 [1,4,0,7,0,9,12,6,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387220
  decide +kernel

theorem step318167 : Forces 13 101 13 [1,4,0,7,0,9,0,6,12,3,8,2] [] Required := by
  refine priced 9999 [(588,p 0x1520e62239482c518820c2),(588,p 0x1120e61e314824418820c2),(589,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step224855 : Forces 13 101 12 [1,4,0,7,0,9,0,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step318163 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318164⟩, True.intro⟩, step318165⟩, True.intro⟩, step318166⟩, True.intro⟩, step318167⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146261 : Forces 13 101 11 [1,4,0,7,0,9,0,6,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step224855
  decide +kernel

theorem step85031 : Forces 13 101 10 [1,4,0,7,0,9,0,6,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step146261
  decide +kernel

theorem step318168 : Forces 13 101 13 [1,4,0,7,0,0,9,6,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step318169 : Forces 13 101 13 [1,4,12,7,0,0,9,6,0,3,8,2] [] Required := by
  refine priced 4 [(1,p 0x54a4a089a2948)] ?_
  decide +kernel

theorem step423947 : Forces 13 101 15 [1,4,0,7,12,0,9,6,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step423948 : Forces 13 101 15 [1,4,14,7,12,0,9,6,0,3,8,2] [] Required := by
  refine collision 0 3 3 5 19 ?_
  decide +kernel

theorem step448158 : Forces 13 101 17 [1,4,0,7,12,14,9,6,0,3,8,2] [16] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step448159 : Forces 13 101 17 [1,4,16,7,12,14,9,6,0,3,8,2] [] Required := by
  refine collision 2 4 5 7 23 ?_
  decide +kernel

theorem step448160 : Forces 13 101 17 [1,4,0,7,12,14,9,6,16,3,8,2] [] Required := by
  refine collision 5 8 8 12 29 ?_
  decide +kernel

theorem step441093 : Forces 13 101 16 [1,4,0,7,12,14,9,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step448158 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step448159⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step448160⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step423949 : Forces 13 101 15 [1,4,0,7,12,14,9,6,0,3,8,2] [] Required := by
  refine advance 6 8 ?_ step441093
  decide +kernel

theorem step423950 : Forces 13 101 15 [1,4,0,7,12,0,9,6,14,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step387221 : Forces 13 101 14 [1,4,0,7,12,0,9,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step423947 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423948⟩, True.intro⟩, True.intro⟩, step423949⟩, True.intro⟩, True.intro⟩, step423950⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318170 : Forces 13 101 13 [1,4,0,7,12,0,9,6,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387221
  decide +kernel

theorem step423951 : Forces 13 101 15 [1,4,0,7,0,12,9,6,0,3,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step423952 : Forces 13 101 15 [1,4,14,7,0,12,9,6,0,3,8,2] [] Required := by
  refine collision 2 4 5 7 21 ?_
  decide +kernel

theorem step423953 : Forces 13 101 15 [1,4,0,7,14,12,9,6,0,3,8,2] [] Required := by
  refine collision 3 5 5 7 21 ?_
  decide +kernel

theorem step423954 : Forces 13 101 15 [1,4,0,7,0,12,9,6,14,3,8,2] [] Required := by
  refine collision 5 8 8 12 27 ?_
  decide +kernel

theorem step387222 : Forces 13 101 14 [1,4,0,7,0,12,9,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step423951 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step423952⟩, True.intro⟩, step423953⟩, True.intro⟩, True.intro⟩, True.intro⟩, step423954⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step318171 : Forces 13 101 13 [1,4,0,7,0,12,9,6,0,3,8,2] [] Required := by
  refine advance 9 12 ?_ step387222
  decide +kernel

theorem step318172 : Forces 13 101 13 [1,4,0,7,0,0,9,6,12,3,8,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step224856 : Forces 13 101 12 [1,4,0,7,0,0,9,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step318168 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step318169⟩, True.intro⟩, step318170⟩, step318171⟩, True.intro⟩, True.intro⟩, step318172⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step146262 : Forces 13 101 11 [1,4,0,7,0,0,9,6,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step224856
  decide +kernel

theorem step85032 : Forces 13 101 10 [1,4,0,7,0,0,9,6,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step146262
  decide +kernel

theorem step85033 : Forces 13 101 10 [1,4,0,7,0,0,0,6,9,3,8,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step40900 : Forces 13 101 9 [1,4,0,7,0,0,0,6,0,3,8,2] [] Required := by
  refine splitGap ?_ step85028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step85029⟩, True.intro⟩, step85030⟩, step85031⟩, step85032⟩, True.intro⟩, step85033⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step18404 : Forces 13 101 8 [1,4,0,7,0,0,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step40894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step40895⟩, True.intro⟩, step40896⟩, step40897⟩, step40898⟩, True.intro⟩, step40899⟩, True.intro⟩, step40900⟩, True.intro⟩
  decide +kernel

end Pure13L101
