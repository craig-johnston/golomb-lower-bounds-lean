import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step21433 : Forces 13 101 8 [3,0,5,0,0,1,0,0,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f1483162882),(1,p 0xcb29a641cc3cd1083122082),(1,p 0x329a688e730d14840e1882)] ?_
  decide +kernel

theorem step48807 : Forces 13 101 9 [3,7,5,0,0,1,0,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62278a41852082902),(1,p 0x6594d320e61e68841842082102),(1,p 0x6534d11ce61a2908)] ?_
  decide +kernel

theorem step48808 : Forces 13 101 9 [3,7,5,8,0,1,0,0,0,0,4,2] [] Required := by
  refine priced 10003 [(278,p 0x32cb299273111ca40c51862883142),(1111,p 0x6594d320e61e3148),(278,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step48809 : Forces 13 101 9 [3,7,5,0,8,1,0,0,0,0,4,2] [] Required := by
  refine priced 10003 [(112,p 0x32cb2992730839478c41862083102),(675,p 0x32cb2992730839468c41862082102),(112,p 0x32caa890730839468c41862082102),(337,p 0x65344f1ce6122106),(1124,p 0xaa689e39cc)] ?_
  decide +kernel

theorem step48810 : Forces 13 101 9 [3,7,5,0,0,1,8,0,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x32ca64a0e21061e68841842082102),(1,p 0x194d3210710830f24420c2104),(1,p 0x55321081a2108),(1,p 0x4a52)] ?_
  decide +kernel

theorem step99462 : Forces 13 101 10 [3,7,5,0,0,1,0,8,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step99463 : Forces 13 101 10 [3,7,5,9,0,1,0,8,0,0,4,2] [] Required := by
  refine priced 10000 [(714,p 0xcb262504c939888c520628c3144),(715,p 0xca64a50448398314a),(714,p 0xba64a503c7398314a)] ?_
  decide +kernel

theorem step99464 : Forces 13 101 10 [3,7,5,0,9,1,0,8,0,0,4,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step99465 : Forces 13 101 10 [3,7,5,0,0,1,9,8,0,0,4,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step252972 : Forces 13 101 12 [3,7,5,0,0,1,0,8,9,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step252973 : Forces 13 101 12 [3,7,5,11,0,1,0,8,9,0,4,2] [] Required := by
  refine priced 10003 [(476,p 0x32629231482649cc3c62903146),(953,p 0x1931492649cc3c62903146)] ?_
  decide +kernel

theorem step252974 : Forces 13 101 12 [3,7,5,0,11,1,0,8,9,0,4,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step252975 : Forces 13 101 12 [3,7,5,0,0,1,11,8,9,0,4,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step252976 : Forces 13 101 12 [3,7,5,0,0,1,0,8,9,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step165636 : Forces 13 101 11 [3,7,5,0,0,1,0,8,9,0,4,2] [] Required := by
  refine splitGap ?_ step252972 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252973⟩, step252974⟩, True.intro⟩, step252975⟩, True.intro⟩, True.intro⟩, step252976⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99466 : Forces 13 101 10 [3,7,5,0,0,1,0,8,9,0,4,2] [] Required := by
  refine advance 0 2 ?_ step165636
  decide +kernel

theorem step99467 : Forces 13 101 10 [3,7,5,0,0,1,0,8,0,9,4,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step48811 : Forces 13 101 9 [3,7,5,0,0,1,0,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step99462 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99463⟩, step99464⟩, True.intro⟩, step99465⟩, True.intro⟩, step99466⟩, step99467⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99468 : Forces 13 101 10 [3,7,5,0,0,1,0,0,8,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step99469 : Forces 13 101 10 [3,7,5,9,0,1,0,0,8,0,4,2] [] Required := by
  refine priced 33 [(1,p 0x1931493299273111ca40c51862882942),(3,p 0x3262924d320e61e3148),(3,p 0x16a5133c7398314a),(2,p 0x4210)] ?_
  decide +kernel

theorem step99470 : Forces 13 101 10 [3,7,5,0,9,1,0,0,8,0,4,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step99471 : Forces 13 101 10 [3,7,5,0,0,1,9,0,8,0,4,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step252977 : Forces 13 101 12 [3,7,5,0,0,1,0,9,8,0,4,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step252978 : Forces 13 101 12 [3,7,5,11,0,1,0,9,8,0,4,2] [] Required := by
  refine priced 10003 [(476,p 0x32629231482649cc3c62903146),(953,p 0x1931492649cc3c62903146)] ?_
  decide +kernel

theorem step252979 : Forces 13 101 12 [3,7,5,0,11,1,0,9,8,0,4,2] [] Required := by
  refine collision 1 3 4 6 12 ?_
  decide +kernel

theorem step252980 : Forces 13 101 12 [3,7,5,0,0,1,11,9,8,0,4,2] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step252981 : Forces 13 101 12 [3,7,5,0,0,1,0,9,8,11,4,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step165637 : Forces 13 101 11 [3,7,5,0,0,1,0,9,8,0,4,2] [] Required := by
  refine splitGap ?_ step252977 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step252978⟩, step252979⟩, True.intro⟩, step252980⟩, True.intro⟩, True.intro⟩, step252981⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99472 : Forces 13 101 10 [3,7,5,0,0,1,0,9,8,0,4,2] [] Required := by
  refine advance 0 2 ?_ step165637
  decide +kernel

theorem step99473 : Forces 13 101 10 [3,7,5,0,0,1,0,0,8,9,4,2] [] Required := by
  refine collision 0 3 9 12 15 ?_
  decide +kernel

theorem step48812 : Forces 13 101 9 [3,7,5,0,0,1,0,0,8,0,4,2] [] Required := by
  refine splitGap ?_ step99468 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99469⟩, step99470⟩, True.intro⟩, step99471⟩, step99472⟩, True.intro⟩, step99473⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48813 : Forces 13 101 9 [3,7,5,0,0,1,0,0,0,8,4,2] [] Required := by
  refine collision 1 3 9 11 12 ?_
  decide +kernel

theorem step21434 : Forces 13 101 8 [3,7,5,0,0,1,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step48807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step48808⟩, step48809⟩, True.intro⟩, step48810⟩, step48811⟩, step48812⟩, step48813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21435 : Forces 13 101 8 [3,0,5,7,0,1,0,0,0,0,4,2] [] Required := by
  refine priced 10000 [(83,p 0x65965930e62241481ca31a3082),(167,p 0x65965324e62241481ca31a3082),(250,p 0x65965324e61e314818a3122082),(500,p 0x32ca6990730f18a4122082),(500,p 0x32aa6890730d18a4122082)] ?_
  decide +kernel

theorem step21436 : Forces 13 101 8 [3,0,5,0,7,1,0,0,0,0,4,2] [] Required := by
  refine priced 10003 [(164,p 0x65965528e612728f1c831a3082),(246,p 0x65965324e612728f18831a3082),(492,p 0x6595d324e610728d1883122082),(573,p 0xca689e39cc10840e1882),(164,p 0x5d344f1ce60e1882)] ?_
  decide +kernel

theorem step21437 : Forces 13 101 8 [3,0,5,0,0,1,7,0,0,0,4,2] [] Required := by
  refine priced 16 [(1,p 0x6594c941c4a0c44d1883122082),(1,p 0x6594c941c420c3cb1483122082),(1,p 0x6554c841c420c3c910830e1882)] ?_
  decide +kernel

theorem step48814 : Forces 13 101 9 [3,0,5,0,0,1,0,7,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f1483162882),(1,p 0x65925282641cc3cd1083122082),(1,p 0x194c94a088e730d14840e1882)] ?_
  decide +kernel

theorem step99474 : Forces 13 101 10 [3,8,5,0,0,1,0,7,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step99475 : Forces 13 101 10 [3,8,5,9,0,1,0,7,0,0,4,2] [] Required := by
  refine priced 10000 [(714,p 0xcb262504c939888c520628c3144),(715,p 0xca64a50448398314a),(714,p 0xba64a503c7398314a)] ?_
  decide +kernel

theorem step99476 : Forces 13 101 10 [3,8,5,0,9,1,0,7,0,0,4,2] [] Required := by
  refine priced 10003 [(656,p 0x1964c4a0992730939478c41862083102),(164,p 0x65325282241cc1ce5122106),(1147,p 0xca64a503c73982108),(164,p 0x1525291e39cc)] ?_
  decide +kernel

theorem step99477 : Forces 13 101 10 [3,8,5,0,0,1,9,7,0,0,4,2] [] Required := by
  refine collision 0 3 6 8 16 ?_
  decide +kernel

theorem step99478 : Forces 13 101 10 [3,8,5,0,0,1,0,7,9,0,4,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step99479 : Forces 13 101 10 [3,8,5,0,0,1,0,7,0,9,4,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step48815 : Forces 13 101 9 [3,8,5,0,0,1,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step99474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99475⟩, step99476⟩, True.intro⟩, step99477⟩, True.intro⟩, step99478⟩, step99479⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48816 : Forces 13 101 9 [3,0,5,8,0,1,0,7,0,0,4,2] [] Required := by
  refine priced 10002 [(81,p 0x32c98941324e62241481ca31a3082),(242,p 0x32c98941324e622394818a3122082),(483,p 0x32c96941324e61e314818a3122082),(807,p 0x195494a0890730d18a4122082)] ?_
  decide +kernel

theorem step48817 : Forces 13 101 9 [3,0,5,0,8,1,0,7,0,0,4,2] [] Required := by
  refine priced 33 [(2,p 0x32c98941324e610728f18831a2082),(1,p 0x32c98941324e610728d1883122082),(1,p 0x32992941120e60e728910830e1882),(1,p 0x1925291e39cc10840e1882),(3,p 0x1084)] ?_
  decide +kernel

theorem step48818 : Forces 13 101 9 [3,0,5,0,0,1,8,7,0,0,4,2] [] Required := by
  refine priced 10 [(1,p 0x32c94940949c4a4c44d1883122082),(1,p 0xca64a5034910830e1882)] ?_
  decide +kernel

theorem step48819 : Forces 13 101 9 [3,0,5,0,0,1,0,7,8,0,4,2] [] Required := by
  refine priced 10002 [(86,p 0x32629231482649cc4d11c831a3082),(948,p 0x32629231482649cc44d1883122082),(87,p 0x3262922d482649cc44d1883122082),(172,p 0x2241cc34910830e1882)] ?_
  decide +kernel

theorem step48820 : Forces 13 101 9 [3,0,5,0,0,1,0,7,0,8,4,2] [] Required := by
  refine priced 10000 [(185,p 0x1931282641cc44f1c83122082),(556,p 0x1931282241cc44d1883122082),(185,p 0x1929282241cc44d1883122082),(833,p 0x1525282241cc34910830e1882),(278,p 0x25291e39cc34910830e1882)] ?_
  decide +kernel

theorem step21438 : Forces 13 101 8 [3,0,5,0,0,1,0,7,0,0,4,2] [] Required := by
  refine splitGap ?_ step48814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48815⟩, True.intro⟩, step48816⟩, step48817⟩, True.intro⟩, step48818⟩, True.intro⟩, step48819⟩, step48820⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48821 : Forces 13 101 9 [3,0,5,0,0,1,0,0,7,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step99480 : Forces 13 101 10 [3,8,5,0,0,1,0,0,7,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step99481 : Forces 13 101 10 [3,8,5,9,0,1,0,0,7,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x64c524ba649cc3c72903146)] ?_
  decide +kernel

theorem step99482 : Forces 13 101 10 [3,8,5,0,9,1,0,0,7,0,4,2] [] Required := by
  refine priced 10000 [(714,p 0x19314932992730939478c41862083102),(715,p 0xc94a4933c73982108),(714,p 0xa52889e39cc)] ?_
  decide +kernel

theorem step99483 : Forces 13 101 10 [3,8,5,0,0,1,9,0,7,0,4,2] [] Required := by
  refine priced 10002 [(1667,p 0x193149264a0e25061e68841842082102),(833,p 0x314a)] ?_
  decide +kernel

theorem step99484 : Forces 13 101 10 [3,8,5,0,0,1,0,9,7,0,4,2] [] Required := by
  refine collision 0 3 7 9 16 ?_
  decide +kernel

theorem step99485 : Forces 13 101 10 [3,8,5,0,0,1,0,0,7,9,4,2] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step48822 : Forces 13 101 9 [3,8,5,0,0,1,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step99480 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99481⟩, step99482⟩, True.intro⟩, step99483⟩, step99484⟩, True.intro⟩, step99485⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48823 : Forces 13 101 9 [3,0,5,8,0,1,0,0,7,0,4,2] [] Required := by
  refine priced 10002 [(1250,p 0x32629255324e61e314818a3122082),(313,p 0x3252924d11ce61a294814a3122082),(312,p 0x44739c1884)] ?_
  decide +kernel

theorem step48824 : Forces 13 101 9 [3,0,5,0,8,1,0,0,7,0,4,2] [] Required := by
  refine priced 10002 [(364,p 0x32629265528e612728f1c831a3082),(60,p 0x32629265324e612728f18831a3082),(243,p 0x32629265324e610728d1883122082),(545,p 0x3262924d120e60e728d10830e1882),(2121,p 0x1084)] ?_
  decide +kernel

theorem step48825 : Forces 13 101 9 [3,0,5,0,0,1,8,0,7,0,4,2] [] Required := by
  refine priced 10001 [(252,p 0x32629264c41c620c4d11c831e3882),(168,p 0x3262924c941c4a0c44f1883122082),(588,p 0x3262924c941c420c3cd1083122082),(337,p 0x325a924c841c420c3c910830e1882),(1092,p 0x1084)] ?_
  decide +kernel

theorem step48826 : Forces 13 101 9 [3,0,5,0,0,1,0,8,7,0,4,2] [] Required := by
  refine priced 10002 [(86,p 0x32629231482649cc4d11c831a3082),(948,p 0x32629231482649cc44d1883122082),(87,p 0x3262922d482649cc44d1883122082),(172,p 0x2241cc34910830e1882)] ?_
  decide +kernel

theorem step48827 : Forces 13 101 9 [3,0,5,0,0,1,0,0,7,8,4,2] [] Required := by
  refine priced 9997 [(45,p 0xcae59cc4d11c831a3082),(128,p 0xcae59cc45118831a3082),(45,p 0xcaa51cc44f18831a3082),(21,p 0xca241cc44f1883122082),(12,p 0xca241cc44d1083122082),(145,p 0xca241cc3cd1083122082),(762,p 0xaa241cc3cd1083122082),(21,p 0xaa241cc3cd10830e1882),(157,p 0x2a890730f18840e1882),(20,p 0x26890730f18840e1882),(140,p 0x22890730f18840e1882),(66,p 0x22890730d10840e1882),(140,p 0x2278e730d10840e1882)] ?_
  decide +kernel

theorem step21439 : Forces 13 101 8 [3,0,5,0,0,1,0,0,7,0,4,2] [] Required := by
  refine splitGap ?_ step48821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48822⟩, True.intro⟩, step48823⟩, step48824⟩, True.intro⟩, step48825⟩, step48826⟩, True.intro⟩, step48827⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21440 : Forces 13 101 8 [3,0,5,0,0,1,0,0,0,7,4,2] [] Required := by
  refine priced 10001 [(667,p 0x32ca649cc44d1883122082),(333,p 0x32aa241cc3cd1883122082),(333,p 0x2a8a241cc3c910830e1882),(667,p 0x2689e39cc34910830e1882)] ?_
  decide +kernel

theorem step10087 : Forces 13 101 7 [3,0,5,0,0,1,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step21433 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21434⟩, True.intro⟩, step21435⟩, step21436⟩, True.intro⟩, step21437⟩, step21438⟩, step21439⟩, step21440⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4024 : Forces 13 101 6 [3,0,5,0,0,1,0,0,0,0,4,2] [] Required := by
  refine advance 10 12 ?_ step10087
  decide +kernel

theorem step21441 : Forces 13 101 8 [3,0,0,5,0,1,0,0,0,0,4,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc4472905962882),(1,p 0xcb29a641cc3c62904922082),(1,p 0xca69a239cc34529038e1882)] ?_
  decide +kernel

theorem step48828 : Forces 13 101 9 [3,7,0,5,0,1,0,0,0,0,4,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step48829 : Forces 13 101 9 [3,7,8,5,0,1,0,0,0,0,4,2] [] Required := by
  refine priced 10003 [(278,p 0x32cb299273111ca40c51862883142),(1111,p 0x6594d320e61e3148),(278,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step48830 : Forces 13 101 9 [3,7,0,5,8,1,0,0,0,0,4,2] [] Required := by
  refine priced 9998 [(769,p 0x32cb2a92730839441c83c618830c2),(385,p 0xba689e39cc)] ?_
  decide +kernel

theorem step48831 : Forces 13 101 9 [3,7,0,5,0,1,8,0,0,0,4,2] [] Required := by
  refine priced 10002 [(714,p 0x32caa4a0e250622394834418820c2),(715,p 0x32ca64a0e21061e314824418820c2),(714,p 0xa5284210)] ?_
  decide +kernel

theorem step99486 : Forces 13 101 10 [3,7,0,5,0,1,0,8,0,0,4,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step99487 : Forces 13 101 10 [3,7,9,5,0,1,0,8,0,0,4,2] [] Required := by
  refine priced 4 [(1,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step99488 : Forces 13 101 10 [3,7,0,5,9,1,0,8,0,0,4,2] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step99489 : Forces 13 101 10 [3,7,0,5,0,1,9,8,0,0,4,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step99490 : Forces 13 101 10 [3,7,0,5,0,1,0,8,9,0,4,2] [] Required := by
  refine priced 8 [(1,p 0x19314916a41324e61e394834418820c2)] ?_
  decide +kernel

theorem step252982 : Forces 13 101 12 [3,7,0,5,0,1,0,8,0,9,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252983 : Forces 13 101 12 [3,7,11,5,0,1,0,8,0,9,4,2] [] Required := by
  refine priced 4 [(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step252984 : Forces 13 101 12 [3,7,0,5,11,1,0,8,0,9,4,2] [] Required := by
  refine priced 10004 [(667,p 0x64c4a0992730839439c834618830c2),(2000,p 0x4a523c739818c6),(1333,p 0x4a52)] ?_
  decide +kernel

theorem step432137 : Forces 13 101 15 [3,7,0,5,0,1,11,8,0,9,4,2] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step432138 : Forces 13 101 15 [3,7,14,5,0,1,11,8,0,9,4,2] [] Required := by
  refine collision 2 4 6 8 19 ?_
  decide +kernel

theorem step432139 : Forces 13 101 15 [3,7,0,5,14,1,11,8,0,9,4,2] [] Required := by
  refine collision 4 6 9 12 15 ?_
  decide +kernel

theorem step432140 : Forces 13 101 15 [3,7,0,5,0,1,11,8,14,9,4,2] [] Required := by
  refine priced 10003 [(417,p 0x22414834618830c2),(833,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step403914 : Forces 13 101 14 [3,7,0,5,0,1,11,8,0,9,4,2] [] Required := by
  refine splitGap ?_ step432137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step432138⟩, True.intro⟩, step432139⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432140⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348998 : Forces 13 101 13 [3,7,0,5,0,1,11,8,0,9,4,2] [] Required := by
  refine advance 9 11 ?_ step403914
  decide +kernel

theorem step252985 : Forces 13 101 12 [3,7,0,5,0,1,11,8,0,9,4,2] [] Required := by
  refine advance 5 7 ?_ step348998
  decide +kernel

theorem step252986 : Forces 13 101 12 [3,7,0,5,0,1,0,8,11,9,4,2] [] Required := by
  refine priced 10002 [(714,p 0x1324e622394834418820c2),(715,p 0x1120e61e314824418820c2)] ?_
  decide +kernel

theorem step165638 : Forces 13 101 11 [3,7,0,5,0,1,0,8,0,9,4,2] [] Required := by
  refine splitGap ?_ step252982 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252983⟩, True.intro⟩, step252984⟩, True.intro⟩, step252985⟩, True.intro⟩, step252986⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99491 : Forces 13 101 10 [3,7,0,5,0,1,0,8,0,9,4,2] [] Required := by
  refine advance 0 2 ?_ step165638
  decide +kernel

theorem step48832 : Forces 13 101 9 [3,7,0,5,0,1,0,8,0,0,4,2] [] Required := by
  refine splitGap ?_ step99486 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99487⟩, True.intro⟩, step99488⟩, True.intro⟩, step99489⟩, True.intro⟩, step99490⟩, step99491⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48833 : Forces 13 101 9 [3,7,0,5,0,1,0,0,8,0,4,2] [] Required := by
  refine priced 10001 [(167,p 0x32629265324e622394834618830c2),(500,p 0x32629265324e622394834418820c2),(666,p 0x3262924d320e61e314824418820c2)] ?_
  decide +kernel

theorem step99492 : Forces 13 101 10 [3,7,0,5,0,1,0,0,0,8,4,2] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step99493 : Forces 13 101 10 [3,7,9,5,0,1,0,0,0,8,4,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step99494 : Forces 13 101 10 [3,7,0,5,9,1,0,0,0,8,4,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step99495 : Forces 13 101 10 [3,7,0,5,0,1,9,0,0,8,4,2] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step252987 : Forces 13 101 12 [3,7,0,5,0,1,0,9,0,8,4,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252988 : Forces 13 101 12 [3,7,11,5,0,1,0,9,0,8,4,2] [] Required := by
  refine priced 4 [(1,p 0xa92941120e61a3148)] ?_
  decide +kernel

theorem step252989 : Forces 13 101 12 [3,7,0,5,11,1,0,9,0,8,4,2] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step252990 : Forces 13 101 12 [3,7,0,5,0,1,11,9,0,8,4,2] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step252991 : Forces 13 101 12 [3,7,0,5,0,1,0,9,11,8,4,2] [] Required := by
  refine priced 10002 [(714,p 0x1324e622394834418820c2),(715,p 0x1120e61e314824418820c2)] ?_
  decide +kernel

theorem step165639 : Forces 13 101 11 [3,7,0,5,0,1,0,9,0,8,4,2] [] Required := by
  refine splitGap ?_ step252987 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252988⟩, True.intro⟩, step252989⟩, True.intro⟩, step252990⟩, True.intro⟩, step252991⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99496 : Forces 13 101 10 [3,7,0,5,0,1,0,9,0,8,4,2] [] Required := by
  refine advance 0 2 ?_ step165639
  decide +kernel

theorem step99497 : Forces 13 101 10 [3,7,0,5,0,1,0,0,9,8,4,2] [] Required := by
  refine priced 8 [(1,p 0x5d324e61e394834418820c2)] ?_
  decide +kernel

theorem step48834 : Forces 13 101 9 [3,7,0,5,0,1,0,0,0,8,4,2] [] Required := by
  refine splitGap ?_ step99492 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99493⟩, True.intro⟩, step99494⟩, True.intro⟩, step99495⟩, step99496⟩, step99497⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21442 : Forces 13 101 8 [3,7,0,5,0,1,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step48828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48829⟩, True.intro⟩, step48830⟩, True.intro⟩, step48831⟩, step48832⟩, step48833⟩, step48834⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21443 : Forces 13 101 8 [3,0,7,5,0,1,0,0,0,0,4,2] [] Required := by
  refine priced 10000 [(83,p 0x65965930e62241481ca31a3082),(167,p 0x65965324e62241481ca31a3082),(250,p 0x65965324e61e314818a3122082),(500,p 0x32ca6990730f18a4122082),(500,p 0x32aa6890730d18a4122082)] ?_
  decide +kernel

theorem step21444 : Forces 13 101 8 [3,0,0,5,7,1,0,0,0,0,4,2] [] Required := by
  refine priced 9999 [(316,p 0x65965324e610728839079a3082),(631,p 0x65965324e61072873905962882),(211,p 0x65344f1ce60e728739038a1082)] ?_
  decide +kernel

theorem step21445 : Forces 13 101 8 [3,0,0,5,0,1,7,0,0,0,4,2] [] Required := by
  refine priced 10000 [(694,p 0x65954941c4a0c4472906922082),(139,p 0x65954941c4a0c4472904922082),(556,p 0x6594c941c420c3c62904922082),(278,p 0x16a50842038a1082),(277,p 0x529421080a1082)] ?_
  decide +kernel

theorem step21446 : Forces 13 101 8 [3,0,0,5,0,1,0,7,0,0,4,2] [] Required := by
  refine priced 13 [(1,p 0x65931282649cc4472906922082),(1,p 0x65525282241cc3462904921882)] ?_
  decide +kernel

theorem step21447 : Forces 13 101 8 [3,0,0,5,0,1,0,0,7,0,4,2] [] Required := by
  refine priced 10003 [(65,p 0x64c524ca649cc44829069a2882),(130,p 0x64c524ca649cc4482906962082),(130,p 0x64c524ca649cc3c72906962082),(130,p 0x64c524ca649cc3c72906922082),(649,p 0x64c524aa649cc3c72905922082),(65,p 0x64c524aa649cc3462905922082),(130,p 0x64c524aa239cc3462905922082)] ?_
  decide +kernel

theorem step21448 : Forces 13 101 8 [3,0,0,5,0,1,0,0,0,7,4,2] [] Required := by
  refine priced 10000 [(435,p 0x32ca649cc4472906922082),(869,p 0x32aa241cc3c62904922082),(435,p 0x268a241cc34629048e1082)] ?_
  decide +kernel

theorem step10088 : Forces 13 101 7 [3,0,0,5,0,1,0,0,0,0,4,2] [] Required := by
  refine splitGap ?_ step21441 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step21442⟩, step21443⟩, True.intro⟩, step21444⟩, True.intro⟩, step21445⟩, step21446⟩, step21447⟩, step21448⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4025 : Forces 13 101 6 [3,0,0,5,0,1,0,0,0,0,4,2] [] Required := by
  refine advance 10 12 ?_ step10088
  decide +kernel

theorem step4026 : Forces 13 101 6 [3,0,0,0,5,1,0,0,0,0,4,2] [] Required := by
  refine collision 4 6 10 12 6 ?_
  decide +kernel

theorem step4027 : Forces 13 101 6 [3,0,0,0,0,1,5,0,0,0,4,2] [] Required := by
  refine collision 5 7 10 12 6 ?_
  decide +kernel

end Pure13L101
