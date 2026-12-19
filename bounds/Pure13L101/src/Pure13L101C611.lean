import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30046 : Forces 13 101 9 [1,0,0,5,0,0,3,0,7,0,2,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c9283934472905962882),(1,p 0x64c52499283913c62904922082),(1,p 0xc528990838f34529038e1882)] ?_
  decide +kernel

theorem step117704 : Forces 13 101 11 [1,8,0,5,0,0,3,0,7,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step117705 : Forces 13 101 11 [1,8,10,5,0,0,3,0,7,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x64c52499283913c62902946)] ?_
  decide +kernel

theorem step117706 : Forces 13 101 11 [1,8,0,5,10,0,3,0,7,0,2,4] [] Required := by
  refine priced 16 [(1,p 0x1931492e5a0e4c831439882c518828c2),(1,p 0x193149264a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step117707 : Forces 13 101 11 [1,8,0,5,0,10,3,0,7,0,2,4] [] Required := by
  refine priced 9999 [(244,p 0x193149325a0e25062239482c418820c2),(976,p 0x193149264a0e25061e39482c418820c2),(243,p 0x193149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step117708 : Forces 13 101 11 [1,8,0,5,0,0,3,10,7,0,2,4] [] Required := by
  refine priced 10001 [(192,p 0x19314918a40c51c9a641483c518828c2),(385,p 0x19314918a40b51c9a239482c518828c2),(577,p 0x64c52499e31482c418820c2)] ?_
  decide +kernel

theorem step117709 : Forces 13 101 11 [1,8,0,5,0,0,3,0,7,10,2,4] [] Required := by
  refine priced 10002 [(278,p 0x64c41c9a239482c518828c2),(833,p 0x54941c89e39482c418820c2),(278,p 0x4c941c89e314824418820c2)] ?_
  decide +kernel

theorem step63768 : Forces 13 101 10 [1,8,0,5,0,0,3,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step117704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117705⟩, True.intro⟩, step117706⟩, step117707⟩, True.intro⟩, step117708⟩, True.intro⟩, step117709⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30047 : Forces 13 101 9 [1,8,0,5,0,0,3,0,7,0,2,4] [] Required := by
  refine advance 0 2 ?_ step63768
  decide +kernel

theorem step30048 : Forces 13 101 9 [1,0,8,5,0,0,3,0,7,0,2,4] [] Required := by
  refine priced 9996 [(312,p 0x32629264b41c9a239481ca3162882),(313,p 0x3262924c941c89e314814a3122082),(625,p 0x325a924c941c89e294814a3122082),(312,p 0x192d49264a0e44f14a4122082)] ?_
  decide +kernel

theorem step30049 : Forces 13 101 9 [1,0,0,5,8,0,3,0,7,0,2,4] [] Required := by
  refine priced 10000 [(179,p 0x32629264b41c99062873105962882),(446,p 0x32629264941c99062873105962882),(89,p 0x32629264941c88e62873105922082),(536,p 0x3262924c941c88e62873105922082)] ?_
  decide +kernel

theorem step30050 : Forces 13 101 9 [1,0,0,5,0,8,3,0,7,0,2,4] [] Required := by
  refine priced 10002 [(294,p 0x3262925c941c4a0c4472906922082),(294,p 0x3262925c941c4a0c4472905922082),(294,p 0x3262924c941c4a0c3c72905922082),(589,p 0x3262924c941c420c3c62904922082)] ?_
  decide +kernel

theorem step30051 : Forces 13 101 9 [1,0,0,5,0,0,3,8,7,0,2,4] [] Required := by
  refine priced 9998 [(833,p 0x326292314818a3934482906962882),(834,p 0x631848a1082)] ?_
  decide +kernel

theorem step30052 : Forces 13 101 9 [1,0,0,5,0,0,3,0,7,8,2,4] [] Required := by
  refine priced 50 [(2,p 0xc9683913c72905922082),(6,p 0x99283913c62904922082),(1,p 0x14a50a1082)] ?_
  decide +kernel

theorem step13825 : Forces 13 101 8 [1,0,0,5,0,0,3,0,7,0,2,4] [] Required := by
  refine splitGap ?_ step30046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30047⟩, step30048⟩, True.intro⟩, step30049⟩, step30050⟩, True.intro⟩, step30051⟩, True.intro⟩, step30052⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13826 : Forces 13 101 8 [1,0,0,5,0,0,3,0,0,7,2,4] [] Required := by
  refine priced 10003 [(87,p 0x32c9883934472906962882),(58,p 0x32c9883933c72905922082),(88,p 0x32c9683913c72905922082),(29,p 0x32b9283913c72905922082),(814,p 0x32a9283913c72905922082),(29,p 0x32a9283913452904922082),(1017,p 0x26890838f2c529048a1082),(581,p 0xa1082)] ?_
  decide +kernel

theorem step13827 : Forces 13 101 8 [1,0,0,0,5,0,3,0,0,0,2,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839320c51e5962882),(1,p 0xcb299283911cc51a4922082),(1,p 0xca6990838f18c51638e1882)] ?_
  decide +kernel

theorem step63769 : Forces 13 101 10 [1,7,0,0,5,0,3,0,0,0,2,4] [9] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step117710 : Forces 13 101 11 [1,7,9,0,5,0,3,0,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831478a41852082902),(1,p 0x32ca64a0e44731468841842082102),(1,p 0x329a6420e3c63142908)] ?_
  decide +kernel

theorem step117711 : Forces 13 101 11 [1,7,9,10,5,0,3,0,0,0,2,4] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step117712 : Forces 13 101 11 [1,7,9,0,5,10,3,0,0,0,2,4] [] Required := by
  refine priced 2 [(1,p 0x5d344841c2908)] ?_
  decide +kernel

theorem step187691 : Forces 13 101 12 [1,7,9,0,5,0,3,10,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step187692 : Forces 13 101 12 [1,7,9,11,5,0,3,10,0,0,2,4] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step187693 : Forces 13 101 12 [1,7,9,0,5,11,3,10,0,0,2,4] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step275674 : Forces 13 101 13 [1,7,9,0,5,0,3,10,11,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step275675 : Forces 13 101 13 [1,7,9,12,5,0,3,10,11,0,2,4] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step275676 : Forces 13 101 13 [1,7,9,0,5,12,3,10,11,0,2,4] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step275677 : Forces 13 101 13 [1,7,9,0,5,0,3,10,11,12,2,4] [] Required := by
  refine priced 9999 [(833,p 0x4c831478a41852082902),(834,p 0x3c63142908)] ?_
  decide +kernel

theorem step187694 : Forces 13 101 12 [1,7,9,0,5,0,3,10,11,0,2,4] [] Required := by
  refine splitGap ?_ step275674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275675⟩, True.intro⟩, step275676⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275677⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187695 : Forces 13 101 12 [1,7,9,0,5,0,3,10,0,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step117713 : Forces 13 101 11 [1,7,9,0,5,0,3,10,0,0,2,4] [] Required := by
  refine splitGap ?_ step187691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187692⟩, True.intro⟩, step187693⟩, True.intro⟩, True.intro⟩, step187694⟩, step187695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187696 : Forces 13 101 12 [1,7,9,0,5,0,3,0,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step187697 : Forces 13 101 12 [1,7,9,11,5,0,3,0,10,0,2,4] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step187698 : Forces 13 101 12 [1,7,9,0,5,11,3,0,10,0,2,4] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step275678 : Forces 13 101 13 [1,7,9,0,5,0,3,11,10,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step275679 : Forces 13 101 13 [1,7,9,12,5,0,3,11,10,0,2,4] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step275680 : Forces 13 101 13 [1,7,9,0,5,12,3,11,10,0,2,4] [] Required := by
  refine collision 0 3 4 6 17 ?_
  decide +kernel

theorem step275681 : Forces 13 101 13 [1,7,9,0,5,0,3,11,10,12,2,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step187699 : Forces 13 101 12 [1,7,9,0,5,0,3,11,10,0,2,4] [] Required := by
  refine splitGap ?_ step275678 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275679⟩, True.intro⟩, step275680⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275681⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187700 : Forces 13 101 12 [1,7,9,0,5,0,3,0,10,11,2,4] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step117714 : Forces 13 101 11 [1,7,9,0,5,0,3,0,10,0,2,4] [] Required := by
  refine splitGap ?_ step187696 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187697⟩, True.intro⟩, step187698⟩, True.intro⟩, step187699⟩, True.intro⟩, step187700⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117715 : Forces 13 101 11 [1,7,9,0,5,0,3,0,0,10,2,4] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step63770 : Forces 13 101 10 [1,7,9,0,5,0,3,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step117710 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step117711⟩, True.intro⟩, step117712⟩, True.intro⟩, step117713⟩, step117714⟩, step117715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117716 : Forces 13 101 11 [1,7,0,9,5,0,3,0,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step117717 : Forces 13 101 11 [1,7,10,9,5,0,3,0,0,0,2,4] [] Required := by
  refine priced 10 [(1,p 0x19653250722398a),(1,p 0x19553250722398a)] ?_
  decide +kernel

theorem step117718 : Forces 13 101 11 [1,7,0,9,5,10,3,0,0,0,2,4] [] Required := by
  refine priced 9998 [(270,p 0x196592d0712830841442083c518828c2),(541,p 0xcb29928388418420a2c418820c2),(540,p 0x6594c941c420c24418820c2),(271,p 0x2e9a2420e)] ?_
  decide +kernel

theorem step187701 : Forces 13 101 12 [1,7,0,9,5,0,3,10,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step187702 : Forces 13 101 12 [1,7,11,9,5,0,3,10,0,0,2,4] [] Required := by
  refine priced 8 [(1,p 0x1964b4a04a4e4483143988)] ?_
  decide +kernel

theorem step187703 : Forces 13 101 12 [1,7,0,9,5,11,3,10,0,0,2,4] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step187704 : Forces 13 101 12 [1,7,0,9,5,0,3,10,11,0,2,4] [] Required := by
  refine priced 10003 [(256,p 0xc98a48c520628e4c931441883c518828c2),(257,p 0xc98a48c5205a8e4c8314398834518828c2),(513,p 0x64c5245a9044831439882c518828c2)] ?_
  decide +kernel

theorem step187705 : Forces 13 101 12 [1,7,0,9,5,0,3,10,0,11,2,4] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step117719 : Forces 13 101 11 [1,7,0,9,5,0,3,10,0,0,2,4] [] Required := by
  refine splitGap ?_ step187701 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187702⟩, True.intro⟩, True.intro⟩, step187703⟩, True.intro⟩, True.intro⟩, step187704⟩, step187705⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187706 : Forces 13 101 12 [1,7,0,9,5,0,3,0,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step187707 : Forces 13 101 12 [1,7,11,9,5,0,3,0,10,0,2,4] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step187708 : Forces 13 101 12 [1,7,0,9,5,11,3,0,10,0,2,4] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step187709 : Forces 13 101 12 [1,7,0,9,5,0,3,11,10,0,2,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step275682 : Forces 13 101 13 [1,7,0,9,5,0,3,0,10,11,2,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step275683 : Forces 13 101 13 [1,7,12,9,5,0,3,0,10,11,2,4] [] Required := by
  refine collision 2 4 8 10 21 ?_
  decide +kernel

theorem step275684 : Forces 13 101 13 [1,7,0,9,5,12,3,0,10,11,2,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step275685 : Forces 13 101 13 [1,7,0,9,5,0,3,12,10,11,2,4] [] Required := by
  refine priced 10 [(1,p 0x44831439882c518828c2),(1,p 0x631818c6),(1,p 0x318c)] ?_
  decide +kernel

theorem step187710 : Forces 13 101 12 [1,7,0,9,5,0,3,0,10,11,2,4] [] Required := by
  refine splitGap ?_ step275682 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275683⟩, True.intro⟩, True.intro⟩, step275684⟩, True.intro⟩, step275685⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117720 : Forces 13 101 11 [1,7,0,9,5,0,3,0,10,0,2,4] [] Required := by
  refine splitGap ?_ step187706 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187707⟩, True.intro⟩, True.intro⟩, step187708⟩, True.intro⟩, step187709⟩, True.intro⟩, step187710⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187711 : Forces 13 101 12 [1,7,0,9,5,0,3,0,0,10,2,4] [11] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step187712 : Forces 13 101 12 [1,7,11,9,5,0,3,0,0,10,2,4] [] Required := by
  refine priced 6 [(1,p 0xca64a0e4473143188)] ?_
  decide +kernel

theorem step187713 : Forces 13 101 12 [1,7,0,9,5,11,3,0,0,10,2,4] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step187714 : Forces 13 101 12 [1,7,0,9,5,0,3,11,0,10,2,4] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step361322 : Forces 13 101 14 [1,7,0,9,5,0,3,0,11,10,2,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step361323 : Forces 13 101 14 [1,7,13,9,5,0,3,0,11,10,2,4] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step361324 : Forces 13 101 14 [1,7,0,9,5,13,3,0,11,10,2,4] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step361325 : Forces 13 101 14 [1,7,0,9,5,0,3,13,11,10,2,4] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step275686 : Forces 13 101 13 [1,7,0,9,5,0,3,0,11,10,2,4] [] Required := by
  refine splitGap ?_ step361322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step361323⟩, True.intro⟩, True.intro⟩, step361324⟩, True.intro⟩, step361325⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187715 : Forces 13 101 12 [1,7,0,9,5,0,3,0,11,10,2,4] [] Required := by
  refine advance 9 11 ?_ step275686
  decide +kernel

theorem step117721 : Forces 13 101 11 [1,7,0,9,5,0,3,0,0,10,2,4] [] Required := by
  refine splitGap ?_ step187711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187712⟩, True.intro⟩, True.intro⟩, step187713⟩, True.intro⟩, step187714⟩, step187715⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step63771 : Forces 13 101 10 [1,7,0,9,5,0,3,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step117716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117717⟩, True.intro⟩, True.intro⟩, step117718⟩, True.intro⟩, step117719⟩, step117720⟩, step117721⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117722 : Forces 13 101 11 [1,7,0,0,5,9,3,0,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step117723 : Forces 13 101 11 [1,7,10,0,5,9,3,0,0,0,2,4] [] Required := by
  refine collision 1 3 4 7 17 ?_
  decide +kernel

theorem step117724 : Forces 13 101 11 [1,7,0,10,5,9,3,0,0,0,2,4] [] Required := by
  refine priced 9998 [(270,p 0x196592d0712830841442083c518828c2),(541,p 0xcb29928388418420a2c418820c2),(540,p 0x6594c941c420c24418820c2),(271,p 0x2e9a2420e)] ?_
  decide +kernel

theorem step117725 : Forces 13 101 11 [1,7,0,0,5,9,3,10,0,0,2,4] [] Required := by
  refine priced 9997 [(120,p 0x1964c4a05a4e25261292913c618830c2),(362,p 0x1964c4a05a4e252612929134518828c2),(120,p 0x1964c4a04a4e252612929134518828c2),(1205,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step187716 : Forces 13 101 12 [1,7,0,0,5,9,3,0,10,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step187717 : Forces 13 101 12 [1,7,11,0,5,9,3,0,10,0,2,4] [] Required := by
  refine priced 2 [(1,p 0x5a9444841c2908)] ?_
  decide +kernel

theorem step187718 : Forces 13 101 12 [1,7,0,11,5,9,3,0,10,0,2,4] [] Required := by
  refine priced 10002 [(294,p 0xc98a499310712830941442083c618830c2),(196,p 0x64c5249928388418420a2c518828c2),(883,p 0x3262924c941c420c2c318818c2)] ?_
  decide +kernel

theorem step187719 : Forces 13 101 12 [1,7,0,0,5,9,3,11,10,0,2,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step187720 : Forces 13 101 12 [1,7,0,0,5,9,3,0,10,11,2,4] [] Required := by
  refine collision 4 7 9 12 17 ?_
  decide +kernel

theorem step117726 : Forces 13 101 11 [1,7,0,0,5,9,3,0,10,0,2,4] [] Required := by
  refine splitGap ?_ step187716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187717⟩, step187718⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187719⟩, True.intro⟩, step187720⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117727 : Forces 13 101 11 [1,7,0,0,5,9,3,0,0,10,2,4] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step63772 : Forces 13 101 10 [1,7,0,0,5,9,3,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step117722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117723⟩, step117724⟩, True.intro⟩, True.intro⟩, True.intro⟩, step117725⟩, step117726⟩, step117727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117728 : Forces 13 101 11 [1,7,0,0,5,0,3,9,0,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step187721 : Forces 13 101 12 [1,7,10,0,5,0,3,9,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831478a41852082902),(1,p 0x196494a04a4e44731468841842082102),(1,p 0xca64a503c63142908)] ?_
  decide +kernel

theorem step361326 : Forces 13 101 14 [1,7,10,11,5,0,3,9,0,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step361327 : Forces 13 101 14 [1,7,10,11,5,13,3,9,0,0,2,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step410097 : Forces 13 101 15 [1,7,10,11,5,0,3,9,13,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step410098 : Forces 13 101 15 [1,7,10,11,5,14,3,9,13,0,2,4] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step410099 : Forces 13 101 15 [1,7,10,11,5,0,3,9,13,14,2,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step361328 : Forces 13 101 14 [1,7,10,11,5,0,3,9,13,0,2,4] [] Required := by
  refine splitGap ?_ step410097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410098⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410099⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410100 : Forces 13 101 15 [1,7,10,11,5,0,3,9,0,13,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step410101 : Forces 13 101 15 [1,7,10,11,5,14,3,9,0,13,2,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step410102 : Forces 13 101 15 [1,7,10,11,5,0,3,9,14,13,2,4] [] Required := by
  refine collision 1 5 8 12 33 ?_
  decide +kernel

theorem step361329 : Forces 13 101 14 [1,7,10,11,5,0,3,9,0,13,2,4] [] Required := by
  refine splitGap ?_ step410100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410101⟩, True.intro⟩, True.intro⟩, step410102⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275687 : Forces 13 101 13 [1,7,10,11,5,0,3,9,0,0,2,4] [] Required := by
  refine splitGap ?_ step361326 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361327⟩, True.intro⟩, True.intro⟩, step361328⟩, step361329⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187722 : Forces 13 101 12 [1,7,10,11,5,0,3,9,0,0,2,4] [] Required := by
  refine advance 6 8 ?_ step275687
  decide +kernel

theorem step187723 : Forces 13 101 12 [1,7,10,0,5,11,3,9,0,0,2,4] [] Required := by
  refine priced 10000 [(1667,p 0xca64a502527162906),(1666,p 0x194c94a02908)] ?_
  decide +kernel

theorem step361330 : Forces 13 101 14 [1,7,10,0,5,0,3,9,11,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step361331 : Forces 13 101 14 [1,7,10,13,5,0,3,9,11,0,2,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step361332 : Forces 13 101 14 [1,7,10,0,5,13,3,9,11,0,2,4] [] Required := by
  refine collision 0 3 4 6 18 ?_
  decide +kernel

theorem step361333 : Forces 13 101 14 [1,7,10,0,5,0,3,9,11,13,2,4] [] Required := by
  refine priced 20 [(2,p 0x4c831478a41852082902),(1,p 0x398c)] ?_
  decide +kernel

theorem step275688 : Forces 13 101 13 [1,7,10,0,5,0,3,9,11,0,2,4] [] Required := by
  refine splitGap ?_ step361330 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361331⟩, True.intro⟩, step361332⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361333⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187724 : Forces 13 101 12 [1,7,10,0,5,0,3,9,11,0,2,4] [] Required := by
  refine advance 6 8 ?_ step275688
  decide +kernel

theorem step187725 : Forces 13 101 12 [1,7,10,0,5,0,3,9,0,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step117729 : Forces 13 101 11 [1,7,10,0,5,0,3,9,0,0,2,4] [] Required := by
  refine splitGap ?_ step187721 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187722⟩, True.intro⟩, step187723⟩, True.intro⟩, True.intro⟩, step187724⟩, step187725⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187726 : Forces 13 101 12 [1,7,0,10,5,0,3,9,0,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c831439882c518828c2),(1,p 0x196494a04a4e447314318824418820c2),(1,p 0x65325281e318a1c318818c2)] ?_
  decide +kernel

theorem step361334 : Forces 13 101 14 [1,7,11,10,5,0,3,9,0,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e4c83143988),(1,p 0x196494a04a4e4473143188),(1,p 0x65325281e318a)] ?_
  decide +kernel

theorem step361335 : Forces 13 101 14 [1,7,11,10,5,13,3,9,0,0,2,4] [] Required := by
  refine collision 2 4 4 7 21 ?_
  decide +kernel

theorem step410103 : Forces 13 101 15 [1,7,11,10,5,0,3,9,13,0,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c83143988),(1,p 0x3262924473143188),(1,p 0x314a1e318a)] ?_
  decide +kernel

theorem step410104 : Forces 13 101 15 [1,7,11,10,5,14,3,9,13,0,2,4] [] Required := by
  refine collision 4 7 7 9 22 ?_
  decide +kernel

theorem step410105 : Forces 13 101 15 [1,7,11,10,5,0,3,9,13,14,2,4] [] Required := by
  refine collision 1 5 8 12 33 ?_
  decide +kernel

theorem step361336 : Forces 13 101 14 [1,7,11,10,5,0,3,9,13,0,2,4] [] Required := by
  refine splitGap ?_ step410103 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410104⟩, True.intro⟩, True.intro⟩, True.intro⟩, step410105⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step361337 : Forces 13 101 14 [1,7,11,10,5,0,3,9,0,13,2,4] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step275689 : Forces 13 101 13 [1,7,11,10,5,0,3,9,0,0,2,4] [] Required := by
  refine splitGap ?_ step361334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361335⟩, True.intro⟩, True.intro⟩, step361336⟩, step361337⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187727 : Forces 13 101 12 [1,7,11,10,5,0,3,9,0,0,2,4] [] Required := by
  refine advance 6 8 ?_ step275689
  decide +kernel

theorem step187728 : Forces 13 101 12 [1,7,0,10,5,11,3,9,0,0,2,4] [] Required := by
  refine priced 9999 [(385,p 0x32c98940c49c4a4c3c518828c2),(384,p 0x32c98940b49c4a4c3c518828c2),(385,p 0x324a5224318818c2)] ?_
  decide +kernel

theorem step187729 : Forces 13 101 12 [1,7,0,10,5,0,3,9,11,0,2,4] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520628e4c931441883c518828c2),(277,p 0xc98a48c520628e4c831441882c518828c2),(1389,p 0x18c6)] ?_
  decide +kernel

theorem step410106 : Forces 13 101 15 [1,7,0,10,5,0,3,9,0,11,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step445440 : Forces 13 101 17 [1,7,14,10,5,0,3,9,0,11,2,4] [16] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c83143988),(1,p 0x6494a04a4e4473143188),(1,p 0x1325281e318a)] ?_
  decide +kernel

theorem step445441 : Forces 13 101 17 [1,7,14,10,5,16,3,9,0,11,2,4] [] Required := by
  refine collision 2 4 4 7 24 ?_
  decide +kernel

theorem step445442 : Forces 13 101 17 [1,7,14,10,5,0,3,9,16,11,2,4] [] Required := by
  refine collision 2 5 8 11 29 ?_
  decide +kernel

theorem step434830 : Forces 13 101 16 [1,7,14,10,5,0,3,9,0,11,2,4] [] Required := by
  refine splitGap ?_ step445440 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step445441⟩, True.intro⟩, True.intro⟩, step445442⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step410107 : Forces 13 101 15 [1,7,14,10,5,0,3,9,0,11,2,4] [] Required := by
  refine advance 3 5 ?_ step434830
  decide +kernel

theorem step410108 : Forces 13 101 15 [1,7,0,10,5,14,3,9,0,11,2,4] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step410109 : Forces 13 101 15 [1,7,0,10,5,0,3,9,14,11,2,4] [] Required := by
  refine priced 10 [(1,p 0x44831439882c518828c2),(1,p 0x34631418c6)] ?_
  decide +kernel

theorem step361338 : Forces 13 101 14 [1,7,0,10,5,0,3,9,0,11,2,4] [] Required := by
  refine splitGap ?_ step410106 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step410107⟩, True.intro⟩, True.intro⟩, step410108⟩, True.intro⟩, True.intro⟩, step410109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275690 : Forces 13 101 13 [1,7,0,10,5,0,3,9,0,11,2,4] [] Required := by
  refine advance 9 11 ?_ step361338
  decide +kernel

theorem step187730 : Forces 13 101 12 [1,7,0,10,5,0,3,9,0,11,2,4] [] Required := by
  refine advance 6 8 ?_ step275690
  decide +kernel

theorem step117730 : Forces 13 101 11 [1,7,0,10,5,0,3,9,0,0,2,4] [] Required := by
  refine splitGap ?_ step187726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187727⟩, True.intro⟩, True.intro⟩, step187728⟩, True.intro⟩, True.intro⟩, step187729⟩, step187730⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117731 : Forces 13 101 11 [1,7,0,0,5,10,3,9,0,0,2,4] [] Required := by
  refine priced 9997 [(120,p 0x1964c4a05a4e25261292913c618830c2),(362,p 0x1964c4a05a4e252612929134518828c2),(120,p 0x1964c4a04a4e252612929134518828c2),(1205,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step117732 : Forces 13 101 11 [1,7,0,0,5,0,3,9,10,0,2,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992629134518828c2)] ?_
  decide +kernel

theorem step117733 : Forces 13 101 11 [1,7,0,0,5,0,3,9,0,10,2,4] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step63773 : Forces 13 101 10 [1,7,0,0,5,0,3,9,0,0,2,4] [] Required := by
  refine splitGap ?_ step117728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117729⟩, step117730⟩, True.intro⟩, step117731⟩, True.intro⟩, True.intro⟩, step117732⟩, step117733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117734 : Forces 13 101 11 [1,7,0,0,5,0,3,0,9,0,2,4] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step187731 : Forces 13 101 12 [1,7,10,0,5,0,3,0,9,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step275691 : Forces 13 101 13 [1,7,10,11,5,0,3,0,9,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step275692 : Forces 13 101 13 [1,7,10,11,5,12,3,0,9,0,2,4] [] Required := by
  refine collision 1 3 4 6 17 ?_
  decide +kernel

theorem step275693 : Forces 13 101 13 [1,7,10,11,5,0,3,12,9,0,2,4] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step275694 : Forces 13 101 13 [1,7,10,11,5,0,3,0,9,12,2,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step187732 : Forces 13 101 12 [1,7,10,11,5,0,3,0,9,0,2,4] [] Required := by
  refine splitGap ?_ step275691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275692⟩, True.intro⟩, step275693⟩, True.intro⟩, step275694⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275695 : Forces 13 101 13 [1,7,10,0,5,11,3,0,9,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step275696 : Forces 13 101 13 [1,7,10,12,5,11,3,0,9,0,2,4] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step361339 : Forces 13 101 14 [1,7,10,0,5,11,3,12,9,0,2,4] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step361340 : Forces 13 101 14 [1,7,10,13,5,11,3,12,9,0,2,4] [] Required := by
  refine collision 1 5 5 9 35 ?_
  decide +kernel

theorem step361341 : Forces 13 101 14 [1,7,10,0,5,11,3,12,9,13,2,4] [] Required := by
  refine collision 4 7 9 12 19 ?_
  decide +kernel

theorem step275697 : Forces 13 101 13 [1,7,10,0,5,11,3,12,9,0,2,4] [] Required := by
  refine splitGap ?_ step361339 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step361340⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step361341⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275698 : Forces 13 101 13 [1,7,10,0,5,11,3,0,9,12,2,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step187733 : Forces 13 101 12 [1,7,10,0,5,11,3,0,9,0,2,4] [] Required := by
  refine splitGap ?_ step275695 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275696⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275697⟩, True.intro⟩, step275698⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275699 : Forces 13 101 13 [1,7,10,0,5,0,3,11,9,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step275700 : Forces 13 101 13 [1,7,10,12,5,0,3,11,9,0,2,4] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step275701 : Forces 13 101 13 [1,7,10,0,5,12,3,11,9,0,2,4] [] Required := by
  refine collision 4 7 7 9 20 ?_
  decide +kernel

theorem step275702 : Forces 13 101 13 [1,7,10,0,5,0,3,11,9,12,2,4] [] Required := by
  refine collision 0 3 9 12 18 ?_
  decide +kernel

theorem step187734 : Forces 13 101 12 [1,7,10,0,5,0,3,11,9,0,2,4] [] Required := by
  refine splitGap ?_ step275699 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275700⟩, True.intro⟩, step275701⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275702⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187735 : Forces 13 101 12 [1,7,10,0,5,0,3,0,9,11,2,4] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step117735 : Forces 13 101 11 [1,7,10,0,5,0,3,0,9,0,2,4] [] Required := by
  refine splitGap ?_ step187731 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step187732⟩, True.intro⟩, step187733⟩, True.intro⟩, step187734⟩, True.intro⟩, step187735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187736 : Forces 13 101 12 [1,7,0,10,5,0,3,0,9,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step275703 : Forces 13 101 13 [1,7,11,10,5,0,3,0,9,0,2,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step275704 : Forces 13 101 13 [1,7,11,10,5,12,3,0,9,0,2,4] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step275705 : Forces 13 101 13 [1,7,11,10,5,0,3,12,9,0,2,4] [] Required := by
  refine collision 2 4 7 9 21 ?_
  decide +kernel

theorem step275706 : Forces 13 101 13 [1,7,11,10,5,0,3,0,9,12,2,4] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step187737 : Forces 13 101 12 [1,7,11,10,5,0,3,0,9,0,2,4] [] Required := by
  refine splitGap ?_ step275703 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step275704⟩, True.intro⟩, step275705⟩, True.intro⟩, step275706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187738 : Forces 13 101 12 [1,7,0,10,5,11,3,0,9,0,2,4] [] Required := by
  refine priced 10003 [(167,p 0xc98a499310712830941442083c618830c2),(833,p 0x64c5249928388418420a2c418820c2),(500,p 0x3262924c941c420c24318818c2)] ?_
  decide +kernel

theorem step187739 : Forces 13 101 12 [1,7,0,10,5,0,3,11,9,0,2,4] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520628e4c931441883c518828c2),(277,p 0xc98a48c520628e4c831441882c518828c2),(1389,p 0x18c6)] ?_
  decide +kernel

theorem step275707 : Forces 13 101 13 [1,7,0,10,5,0,3,0,9,11,2,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step275708 : Forces 13 101 13 [1,7,12,10,5,0,3,0,9,11,2,4] [] Required := by
  refine collision 2 4 8 11 22 ?_
  decide +kernel

theorem step275709 : Forces 13 101 13 [1,7,0,10,5,12,3,0,9,11,2,4] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step275710 : Forces 13 101 13 [1,7,0,10,5,0,3,12,9,11,2,4] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step187740 : Forces 13 101 12 [1,7,0,10,5,0,3,0,9,11,2,4] [] Required := by
  refine splitGap ?_ step275707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275708⟩, True.intro⟩, True.intro⟩, step275709⟩, True.intro⟩, step275710⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117736 : Forces 13 101 11 [1,7,0,10,5,0,3,0,9,0,2,4] [] Required := by
  refine splitGap ?_ step187736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187737⟩, True.intro⟩, True.intro⟩, step187738⟩, True.intro⟩, step187739⟩, True.intro⟩, step187740⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step187741 : Forces 13 101 12 [1,7,0,0,5,10,3,0,9,0,2,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step187742 : Forces 13 101 12 [1,7,11,0,5,10,3,0,9,0,2,4] [] Required := by
  refine collision 1 3 4 7 18 ?_
  decide +kernel

theorem step187743 : Forces 13 101 12 [1,7,0,11,5,10,3,0,9,0,2,4] [] Required := by
  refine priced 10003 [(167,p 0xc98a499310712830941442083c618830c2),(833,p 0x64c5249928388418420a2c418820c2),(500,p 0x3262924c941c420c24318818c2)] ?_
  decide +kernel

theorem step187744 : Forces 13 101 12 [1,7,0,0,5,10,3,11,9,0,2,4] [] Required := by
  refine priced 10006 [(385,p 0xc98a48c520628e314616a29344818838c2),(1153,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step187745 : Forces 13 101 12 [1,7,0,0,5,10,3,0,9,11,2,4] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step117737 : Forces 13 101 11 [1,7,0,0,5,10,3,0,9,0,2,4] [] Required := by
  refine splitGap ?_ step187741 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step187742⟩, step187743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step187744⟩, True.intro⟩, step187745⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117738 : Forces 13 101 11 [1,7,0,0,5,0,3,10,9,0,2,4] [] Required := by
  refine priced 12 [(1,p 0x19314918a40c51c992629134518828c2)] ?_
  decide +kernel

theorem step117739 : Forces 13 101 11 [1,7,0,0,5,0,3,0,9,10,2,4] [] Required := by
  refine priced 10000 [(476,p 0x64b41c990628f2c518828c2),(1429,p 0x4c841c78e628b24318818c2)] ?_
  decide +kernel

theorem step63774 : Forces 13 101 10 [1,7,0,0,5,0,3,0,9,0,2,4] [] Required := by
  refine splitGap ?_ step117734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117735⟩, step117736⟩, True.intro⟩, step117737⟩, True.intro⟩, step117738⟩, True.intro⟩, step117739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117740 : Forces 13 101 11 [1,7,0,0,5,0,3,0,0,9,2,4] [10] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step275711 : Forces 13 101 13 [1,7,10,0,5,0,3,0,0,9,2,4] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831478a41852082902),(1,p 0xca64a0e44731468841842082102),(1,p 0x9a6420e3c63142908)] ?_
  decide +kernel

theorem step275712 : Forces 13 101 13 [1,7,10,12,5,0,3,0,0,9,2,4] [] Required := by
  refine collision 1 3 3 5 17 ?_
  decide +kernel

theorem step275713 : Forces 13 101 13 [1,7,10,0,5,12,3,0,0,9,2,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step275714 : Forces 13 101 13 [1,7,10,0,5,0,3,12,0,9,2,4] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step275715 : Forces 13 101 13 [1,7,10,0,5,0,3,0,12,9,2,4] [] Required := by
  refine priced 10000 [(833,p 0x264a0e3c731458a41842082102),(1667,p 0x992838f1cc5162106)] ?_
  decide +kernel

theorem step187746 : Forces 13 101 12 [1,7,10,0,5,0,3,0,0,9,2,4] [] Required := by
  refine splitGap ?_ step275711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step275712⟩, True.intro⟩, step275713⟩, True.intro⟩, step275714⟩, step275715⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117741 : Forces 13 101 11 [1,7,10,0,5,0,3,0,0,9,2,4] [] Required := by
  refine advance 9 11 ?_ step187746
  decide +kernel

theorem step117742 : Forces 13 101 11 [1,7,0,10,5,0,3,0,0,9,2,4] [] Required := by
  refine collision 3 5 9 12 15 ?_
  decide +kernel

theorem step117743 : Forces 13 101 11 [1,7,0,0,5,10,3,0,0,9,2,4] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step275716 : Forces 13 101 13 [1,7,0,0,5,0,3,10,0,9,2,4] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step410110 : Forces 13 101 15 [1,7,12,0,5,0,3,10,0,9,2,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831478a41852082902),(1,p 0x6494a04a4e44731468841842082102),(1,p 0x264a503c63142908)] ?_
  decide +kernel

theorem step410111 : Forces 13 101 15 [1,7,12,14,5,0,3,10,0,9,2,4] [] Required := by
  refine collision 1 3 3 5 19 ?_
  decide +kernel

theorem step410112 : Forces 13 101 15 [1,7,12,0,5,14,3,10,0,9,2,4] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step410113 : Forces 13 101 15 [1,7,12,0,5,0,3,10,14,9,2,4] [] Required := by
  refine priced 9999 [(833,p 0x4c831478a41852082902),(834,p 0x3c63142908)] ?_
  decide +kernel

theorem step361342 : Forces 13 101 14 [1,7,12,0,5,0,3,10,0,9,2,4] [] Required := by
  refine splitGap ?_ step410110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step410111⟩, True.intro⟩, step410112⟩, True.intro⟩, True.intro⟩, step410113⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step275717 : Forces 13 101 13 [1,7,12,0,5,0,3,10,0,9,2,4] [] Required := by
  refine advance 6 8 ?_ step361342
  decide +kernel

theorem step275718 : Forces 13 101 13 [1,7,0,12,5,0,3,10,0,9,2,4] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step275719 : Forces 13 101 13 [1,7,0,0,5,12,3,10,0,9,2,4] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step275720 : Forces 13 101 13 [1,7,0,0,5,0,3,10,12,9,2,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step187747 : Forces 13 101 12 [1,7,0,0,5,0,3,10,0,9,2,4] [] Required := by
  refine splitGap ?_ step275716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step275717⟩, step275718⟩, True.intro⟩, step275719⟩, True.intro⟩, True.intro⟩, step275720⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step117744 : Forces 13 101 11 [1,7,0,0,5,0,3,10,0,9,2,4] [] Required := by
  refine advance 9 11 ?_ step187747
  decide +kernel

theorem step117745 : Forces 13 101 11 [1,7,0,0,5,0,3,0,10,9,2,4] [] Required := by
  refine priced 10000 [(476,p 0x64b41c990628f2c518828c2),(1429,p 0x4c841c78e628b24318818c2)] ?_
  decide +kernel

theorem step63775 : Forces 13 101 10 [1,7,0,0,5,0,3,0,0,9,2,4] [] Required := by
  refine splitGap ?_ step117740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step117741⟩, step117742⟩, True.intro⟩, step117743⟩, True.intro⟩, step117744⟩, step117745⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30053 : Forces 13 101 9 [1,7,0,0,5,0,3,0,0,0,2,4] [] Required := by
  refine splitGap ?_ step63769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step63770⟩, step63771⟩, True.intro⟩, step63772⟩, True.intro⟩, step63773⟩, step63774⟩, step63775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step13828 : Forces 13 101 8 [1,7,0,0,5,0,3,0,0,0,2,4] [] Required := by
  refine advance 0 2 ?_ step30053
  decide +kernel

end Pure13L101
