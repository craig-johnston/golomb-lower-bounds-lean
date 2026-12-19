import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step7899 : Forces 13 101 7 [1,0,0,4,0,0,3,0,0,0,5,2] [6] Required := by
  refine priced 18 [(1,p 0xcb2c9283934472905962882),(1,p 0xcb299283913c62904922082),(1,p 0xca6990838f34529038e1882)] ?_
  decide +kernel

theorem step7900 : Forces 13 101 7 [1,6,0,4,0,0,3,0,0,0,5,2] [] Required := by
  refine collision 0 2 10 12 7 ?_
  decide +kernel

theorem step7901 : Forces 13 101 7 [1,0,6,4,0,0,3,0,0,0,5,2] [] Required := by
  refine priced 10000 [(263,p 0x65964c41c9a241481ca3162882),(526,p 0x6594c941c89e314814a3122082),(395,p 0x6574c941c89e314814a3122082),(132,p 0x6574c941c89a294814a3122082),(263,p 0x32aa6420e44b14a4122082)] ?_
  decide +kernel

theorem step38110 : Forces 13 101 9 [1,0,0,4,6,0,3,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c99062873105962882),(1,p 0x6594c941c88e62863104922082),(1,p 0x329a6420e3c631438e1882)] ?_
  decide +kernel

theorem step218254 : Forces 13 101 12 [1,8,0,4,6,0,3,0,0,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c831439882c518828c2),(1,p 0x32ca64a0e447314318824418820c2),(1,p 0x194d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step218255 : Forces 13 101 12 [1,8,11,4,6,0,3,0,0,0,5,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4c83143988),(1,p 0x32ca64a0e4473143188),(1,p 0x194d321071e318a)] ?_
  decide +kernel

theorem step218256 : Forces 13 101 12 [1,8,0,4,6,11,3,0,0,0,5,2] [] Required := by
  refine priced 41 [(2,p 0x1965931071483094144a083c718838c2),(1,p 0x19653250710830841442083c518828c2)] ?_
  decide +kernel

theorem step218257 : Forces 13 101 12 [1,8,0,4,6,0,3,11,0,0,5,2] [] Required := by
  refine priced 49 [(2,p 0x1964c4a0624e4c831441883c518828c2),(1,p 0x1964a4a0524e44831441882c518828c2),(1,p 0x1964a4a0524e44831439882c518828c2),(1,p 0x1964a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step311410 : Forces 13 101 13 [1,8,0,4,6,0,3,0,11,0,5,2] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311411 : Forces 13 101 13 [1,8,12,4,6,0,3,0,11,0,5,2] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step311412 : Forces 13 101 13 [1,8,0,4,6,12,3,0,11,0,5,2] [] Required := by
  refine priced 10006 [(556,p 0xc98a49931071283094144a083c718838c2),(185,p 0x64c5249928388418420a2c518828c2)] ?_
  decide +kernel

theorem step311413 : Forces 13 101 13 [1,8,0,4,6,0,3,12,11,0,5,2] [] Required := by
  refine priced 10002 [(645,p 0xc98a48c520628e4c831441883c518828c2),(323,p 0x64c524529044731439882c518828c2)] ?_
  decide +kernel

theorem step382729 : Forces 13 101 14 [1,8,0,4,6,0,3,0,11,12,5,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step382730 : Forces 13 101 14 [1,8,13,4,6,0,3,0,11,12,5,2] [] Required := by
  refine collision 2 4 9 11 17 ?_
  decide +kernel

theorem step382731 : Forces 13 101 14 [1,8,0,4,6,13,3,0,11,12,5,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step382732 : Forces 13 101 14 [1,8,0,4,6,0,3,13,11,12,5,2] [] Required := by
  refine priced 10002 [(645,p 0x4c831441883c518828c2),(323,p 0x44731439882c518828c2)] ?_
  decide +kernel

theorem step311414 : Forces 13 101 13 [1,8,0,4,6,0,3,0,11,12,5,2] [] Required := by
  refine splitGap ?_ step382729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382730⟩, True.intro⟩, True.intro⟩, step382731⟩, True.intro⟩, step382732⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218258 : Forces 13 101 12 [1,8,0,4,6,0,3,0,11,0,5,2] [] Required := by
  refine splitGap ?_ step311410 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311411⟩, True.intro⟩, True.intro⟩, step311412⟩, True.intro⟩, step311413⟩, True.intro⟩, step311414⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311415 : Forces 13 101 13 [1,8,0,4,6,0,3,0,0,11,5,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311416 : Forces 13 101 13 [1,8,12,4,6,0,3,0,0,11,5,2] [] Required := by
  refine collision 2 4 9 11 16 ?_
  decide +kernel

theorem step311417 : Forces 13 101 13 [1,8,0,4,6,12,3,0,0,11,5,2] [] Required := by
  refine collision 4 6 9 12 18 ?_
  decide +kernel

theorem step311418 : Forces 13 101 13 [1,8,0,4,6,0,3,12,0,11,5,2] [] Required := by
  refine priced 9997 [(345,p 0x64c4a0624e4c831441883c518828c2),(345,p 0x64a4a0524e44831441882c518828c2),(344,p 0x64a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step382733 : Forces 13 101 14 [1,8,0,4,6,0,3,0,12,11,5,2] [13] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step382734 : Forces 13 101 14 [1,8,13,4,6,0,3,0,12,11,5,2] [] Required := by
  refine collision 2 5 8 10 23 ?_
  decide +kernel

theorem step382735 : Forces 13 101 14 [1,8,0,4,6,13,3,0,12,11,5,2] [] Required := by
  refine collision 5 7 9 11 16 ?_
  decide +kernel

theorem step382736 : Forces 13 101 14 [1,8,0,4,6,0,3,13,12,11,5,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step311419 : Forces 13 101 13 [1,8,0,4,6,0,3,0,12,11,5,2] [] Required := by
  refine splitGap ?_ step382733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step382734⟩, True.intro⟩, True.intro⟩, step382735⟩, True.intro⟩, step382736⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218259 : Forces 13 101 12 [1,8,0,4,6,0,3,0,0,11,5,2] [] Required := by
  refine splitGap ?_ step311415 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311416⟩, True.intro⟩, True.intro⟩, step311417⟩, True.intro⟩, step311418⟩, step311419⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140576 : Forces 13 101 11 [1,8,0,4,6,0,3,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step218254 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218255⟩, True.intro⟩, True.intro⟩, step218256⟩, True.intro⟩, step218257⟩, step218258⟩, step218259⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79991 : Forces 13 101 10 [1,8,0,4,6,0,3,0,0,0,5,2] [] Required := by
  refine advance 3 5 ?_ step140576
  decide +kernel

theorem step38111 : Forces 13 101 9 [1,8,0,4,6,0,3,0,0,0,5,2] [] Required := by
  refine advance 0 2 ?_ step79991
  decide +kernel

theorem step38112 : Forces 13 101 9 [1,0,8,4,6,0,3,0,0,0,5,2] [] Required := by
  refine priced 10 [(1,p 0x32cb2520e44831439881cc3162882)] ?_
  decide +kernel

theorem step38113 : Forces 13 101 9 [1,0,0,4,6,8,3,0,0,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0x32cb2620e310614828941089e3882),(909,p 0xcb299283884184922082),(545,p 0x6534c841c38e1882)] ?_
  decide +kernel

theorem step38114 : Forces 13 101 9 [1,0,0,4,6,0,3,8,0,0,5,2] [] Required := by
  refine priced 50 [(2,p 0x32c98940c49c99062883106962882),(1,p 0x32c94940a49c89062883106962882),(2,p 0x32c94940a49c89062883105962882),(1,p 0xb52838a1082)] ?_
  decide +kernel

theorem step38115 : Forces 13 101 9 [1,0,0,4,6,0,3,0,8,0,5,2] [] Required := by
  refine priced 10000 [(278,p 0x32629264c41c99262883107962882),(555,p 0x32629254a41c89062873105962882),(278,p 0x3262924c941c88e62873105922082),(556,p 0x294a0a1082),(277,p 0xa1082)] ?_
  decide +kernel

theorem step38116 : Forces 13 101 9 [1,0,0,4,6,0,3,0,0,8,5,2] [] Required := by
  refine priced 10003 [(462,p 0x1964c41c99062883107962882),(153,p 0x1954941c89062873105962882),(154,p 0x1954941c88e62873105962882),(308,p 0x194c941c88e62873105922082),(1000,p 0xa1082)] ?_
  decide +kernel

theorem step17108 : Forces 13 101 8 [1,0,0,4,6,0,3,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step38110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38111⟩, step38112⟩, True.intro⟩, True.intro⟩, step38113⟩, True.intro⟩, step38114⟩, step38115⟩, step38116⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7902 : Forces 13 101 7 [1,0,0,4,6,0,3,0,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step17108
  decide +kernel

theorem step38117 : Forces 13 101 9 [1,0,0,4,0,6,3,0,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c4472905962882),(1,p 0x6594c941c420c3c62904922082),(1,p 0x329a6420e34529038e1882)] ?_
  decide +kernel

theorem step38118 : Forces 13 101 9 [1,8,0,4,0,6,3,0,0,0,5,2] [] Required := by
  refine collision 0 2 5 7 9 ?_
  decide +kernel

theorem step38119 : Forces 13 101 9 [1,0,8,4,0,6,3,0,0,0,5,2] [] Required := by
  refine priced 10000 [(909,p 0x32caa4a0e25061e394818a3122082),(227,p 0x32ca64a0e21061e314814a3122082),(228,p 0x19553250710830f14a4122082),(454,p 0x65344841c420c14a50e1882)] ?_
  decide +kernel

theorem step38120 : Forces 13 101 9 [1,0,0,4,8,6,3,0,0,0,5,2] [] Required := by
  refine priced 10002 [(182,p 0x32cb2620e310614828941089e3882),(909,p 0xcb299283884184922082),(545,p 0x6534c841c38e1882)] ?_
  decide +kernel

theorem step38121 : Forces 13 101 9 [1,0,0,4,0,6,3,8,0,0,5,2] [] Required := by
  refine priced 9997 [(588,p 0x32c98940c49c624c4c829089a3082),(1177,p 0xa52838a1082),(588,p 0x38a1082)] ?_
  decide +kernel

theorem step38122 : Forces 13 101 9 [1,0,0,4,0,6,3,0,8,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c72904922082)] ?_
  decide +kernel

theorem step140577 : Forces 13 101 11 [1,0,0,4,0,6,3,0,0,8,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c4472905962882),(1,p 0x194c941c420c3c62904922082),(1,p 0x9a6420e34529038e1882)] ?_
  decide +kernel

theorem step140578 : Forces 13 101 11 [1,10,0,4,0,6,3,0,0,8,5,2] [] Required := by
  refine priced 10002 [(1429,p 0xca64a0e21061e394824418820c2),(1428,p 0x26890838529418c6)] ?_
  decide +kernel

theorem step140579 : Forces 13 101 11 [1,0,10,4,0,6,3,0,0,8,5,2] [] Required := by
  refine priced 10001 [(139,p 0xcb2620e29062241481ca31a3082),(555,p 0xca64a0e21061e394814a3122082),(695,p 0x653250710830f18a4122082),(555,p 0x1344841c420c14a50a1082)] ?_
  decide +kernel

theorem step140580 : Forces 13 101 11 [1,0,0,4,10,6,3,0,0,8,5,2] [] Required := by
  refine priced 8 [(1,p 0x3299283884184922082),(1,p 0x26890838841848a1082)] ?_
  decide +kernel

theorem step140581 : Forces 13 101 11 [1,0,0,4,0,6,3,10,0,8,5,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step140582 : Forces 13 101 11 [1,0,0,4,0,6,3,0,10,8,5,2] [] Required := by
  refine priced 10002 [(714,p 0x54941c4a0c3c72904922082),(357,p 0x4c941c420c3c72904922082),(358,p 0x4c941c420c3c62904922082),(357,p 0x4c841c420c3c629048e1882)] ?_
  decide +kernel

theorem step79992 : Forces 13 101 10 [1,0,0,4,0,6,3,0,0,8,5,2] [] Required := by
  refine splitGap ?_ step140577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step140578⟩, step140579⟩, True.intro⟩, step140580⟩, True.intro⟩, True.intro⟩, step140581⟩, step140582⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38123 : Forces 13 101 9 [1,0,0,4,0,6,3,0,0,8,5,2] [] Required := by
  refine advance 5 7 ?_ step79992
  decide +kernel

theorem step17109 : Forces 13 101 8 [1,0,0,4,0,6,3,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step38117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38118⟩, step38119⟩, True.intro⟩, step38120⟩, True.intro⟩, True.intro⟩, step38121⟩, step38122⟩, step38123⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7903 : Forces 13 101 7 [1,0,0,4,0,6,3,0,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step17109
  decide +kernel

theorem step38124 : Forces 13 101 9 [1,0,0,4,0,0,3,6,0,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x65931281293934472905962882),(1,p 0x65925281293913c62904922082),(1,p 0x32992940f34529038e1882)] ?_
  decide +kernel

theorem step38125 : Forces 13 101 9 [1,8,0,4,0,0,3,6,0,0,5,2] [] Required := by
  refine collision 0 2 6 8 9 ?_
  decide +kernel

theorem step38126 : Forces 13 101 9 [1,0,8,4,0,0,3,6,0,0,5,2] [] Required := by
  refine priced 10005 [(242,p 0x32c98940c49c9a2414820a3162882),(81,p 0x32c98940c49c9a239481ca3162882),(242,p 0x32c98940b49c9a239481ca3162882),(282,p 0x32a92940949c89a294814a3122082),(161,p 0x32a92940949c896294814a3122082),(282,p 0x194c94a04a4e44b14a4122082),(283,p 0x324a5244b14a40e1882)] ?_
  decide +kernel

theorem step38127 : Forces 13 101 9 [1,0,0,4,8,0,3,6,0,0,5,2] [] Required := by
  refine priced 50 [(2,p 0x32c98940c49c99062883106962882),(1,p 0x32c94940a49c89062883106962882),(2,p 0x32c94940a49c89062883105962882),(1,p 0xb52838a1082)] ?_
  decide +kernel

theorem step38128 : Forces 13 101 9 [1,0,0,4,0,8,3,6,0,0,5,2] [] Required := by
  refine priced 9997 [(588,p 0x32c98940c49c624c4c829089a3082),(1177,p 0xa52838a1082),(588,p 0x38a1082)] ?_
  decide +kernel

theorem step38129 : Forces 13 101 9 [1,0,0,4,0,0,3,6,8,0,5,2] [] Required := by
  refine priced 9998 [(408,p 0x326292314818a3974c92907962882),(204,p 0x326292314818a3934472905962882),(204,p 0x19314918a4133c72905962882),(1735,p 0x38a1082)] ?_
  decide +kernel

theorem step38130 : Forces 13 101 9 [1,0,0,4,0,0,3,6,0,8,5,2] [] Required := by
  refine priced 9998 [(714,p 0x1931281893934482905962882),(715,p 0x12948f2c529048a1082),(714,p 0x3c529448a1082),(714,p 0x38a1082)] ?_
  decide +kernel

theorem step17110 : Forces 13 101 8 [1,0,0,4,0,0,3,6,0,0,5,2] [] Required := by
  refine splitGap ?_ step38124 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38125⟩, step38126⟩, True.intro⟩, step38127⟩, step38128⟩, True.intro⟩, True.intro⟩, step38129⟩, step38130⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7904 : Forces 13 101 7 [1,0,0,4,0,0,3,6,0,0,5,2] [] Required := by
  refine advance 10 12 ?_ step17110
  decide +kernel

theorem step38131 : Forces 13 101 9 [1,0,0,4,0,0,3,0,6,0,5,2] [8] Required := by
  refine priced 18 [(1,p 0x64c524c9283934472905962882),(1,p 0x64c52499283913c62904922082),(1,p 0xc528990838f34529038e1882)] ?_
  decide +kernel

theorem step140583 : Forces 13 101 11 [1,8,0,4,0,0,3,0,6,0,5,2] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step218260 : Forces 13 101 12 [1,8,10,4,0,0,3,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step218261 : Forces 13 101 12 [1,8,10,4,11,0,3,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step218262 : Forces 13 101 12 [1,8,10,4,0,11,3,0,6,0,5,2] [] Required := by
  refine collision 2 4 5 7 14 ?_
  decide +kernel

theorem step218263 : Forces 13 101 12 [1,8,10,4,0,0,3,11,6,0,5,2] [] Required := by
  refine collision 2 4 6 8 14 ?_
  decide +kernel

theorem step218264 : Forces 13 101 12 [1,8,10,4,0,0,3,0,6,11,5,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step140584 : Forces 13 101 11 [1,8,10,4,0,0,3,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step218260 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step218261⟩, step218262⟩, True.intro⟩, step218263⟩, True.intro⟩, step218264⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step218265 : Forces 13 101 12 [1,8,0,4,10,0,3,0,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step218266 : Forces 13 101 12 [1,8,11,4,10,0,3,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step218267 : Forces 13 101 12 [1,8,0,4,10,11,3,0,6,0,5,2] [] Required := by
  refine collision 3 5 5 7 14 ?_
  decide +kernel

theorem step218268 : Forces 13 101 12 [1,8,0,4,10,0,3,11,6,0,5,2] [] Required := by
  refine collision 3 5 6 8 14 ?_
  decide +kernel

theorem step218269 : Forces 13 101 12 [1,8,0,4,10,0,3,0,6,11,5,2] [] Required := by
  refine priced 7 [(1,p 0x2a520e44731439882c418820c2)] ?_
  decide +kernel

theorem step140585 : Forces 13 101 11 [1,8,0,4,10,0,3,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step218265 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218266⟩, True.intro⟩, True.intro⟩, step218267⟩, True.intro⟩, step218268⟩, True.intro⟩, step218269⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140586 : Forces 13 101 11 [1,8,0,4,0,10,3,0,6,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step218270 : Forces 13 101 12 [1,8,0,4,0,0,3,10,6,0,5,2] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step218271 : Forces 13 101 12 [1,8,11,4,0,0,3,10,6,0,5,2] [] Required := by
  refine collision 1 3 6 9 19 ?_
  decide +kernel

theorem step218272 : Forces 13 101 12 [1,8,0,4,11,0,3,10,6,0,5,2] [] Required := by
  refine priced 9999 [(370,p 0xc98a48c5205a8e4c831439882c518828c2),(741,p 0xc98a48a520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step218273 : Forces 13 101 12 [1,8,0,4,0,11,3,10,6,0,5,2] [] Required := by
  refine priced 7 [(1,p 0x32629229481e39482c418820c2)] ?_
  decide +kernel

theorem step218274 : Forces 13 101 12 [1,8,0,4,0,0,3,10,6,11,5,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step140587 : Forces 13 101 11 [1,8,0,4,0,0,3,10,6,0,5,2] [] Required := by
  refine splitGap ?_ step218270 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step218271⟩, True.intro⟩, step218272⟩, step218273⟩, True.intro⟩, True.intro⟩, True.intro⟩, step218274⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140588 : Forces 13 101 11 [1,8,0,4,0,0,3,0,6,10,5,2] [] Required := by
  refine priced 10001 [(106,p 0x64c41c9a239482c518828c2),(107,p 0x64b41c99e39482c518828c2),(106,p 0x64b41c99e39482c418820c2),(958,p 0x54941c89e39482c418820c2),(106,p 0x4c941c89e314824418820c2)] ?_
  decide +kernel

theorem step79993 : Forces 13 101 10 [1,8,0,4,0,0,3,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step140583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140584⟩, True.intro⟩, step140585⟩, step140586⟩, True.intro⟩, step140587⟩, True.intro⟩, step140588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38132 : Forces 13 101 9 [1,8,0,4,0,0,3,0,6,0,5,2] [] Required := by
  refine advance 0 2 ?_ step79993
  decide +kernel

theorem step38133 : Forces 13 101 9 [1,0,8,4,0,0,3,0,6,0,5,2] [] Required := by
  refine priced 9999 [(64,p 0x32629264c41c9a239481ca3162882),(513,p 0x32629254a41c99e394814a3162882),(577,p 0x3262924c941c99e314814a3122082),(192,p 0x3262924c941c89a294814a3122082),(128,p 0x3252924c941c896294814a3122082)] ?_
  decide +kernel

theorem step38134 : Forces 13 101 9 [1,0,0,4,8,0,3,0,6,0,5,2] [] Required := by
  refine priced 10000 [(357,p 0x32629264c41c99262883107962882),(143,p 0x32629264c41c99062873106962882),(71,p 0x32629254a41c88e62873105962882),(572,p 0x3262924c941c78e62873105922082)] ?_
  decide +kernel

theorem step38135 : Forces 13 101 9 [1,0,0,4,0,8,3,0,6,0,5,2] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3c72904922082)] ?_
  decide +kernel

theorem step38136 : Forces 13 101 9 [1,0,0,4,0,0,3,8,6,0,5,2] [] Required := by
  refine priced 9998 [(408,p 0x326292314818a3974c92907962882),(204,p 0x326292314818a3934472905962882),(204,p 0x19314918a4133c72905962882),(1735,p 0x38a1082)] ?_
  decide +kernel

theorem step38137 : Forces 13 101 9 [1,0,0,4,0,0,3,0,6,8,5,2] [] Required := by
  refine priced 2 [(1,p 0x890838f2c529048a1082)] ?_
  decide +kernel

theorem step17111 : Forces 13 101 8 [1,0,0,4,0,0,3,0,6,0,5,2] [] Required := by
  refine splitGap ?_ step38131 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38132⟩, step38133⟩, True.intro⟩, step38134⟩, step38135⟩, True.intro⟩, step38136⟩, True.intro⟩, step38137⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7905 : Forces 13 101 7 [1,0,0,4,0,0,3,0,6,0,5,2] [] Required := by
  refine advance 10 12 ?_ step17111
  decide +kernel

theorem step38138 : Forces 13 101 9 [1,0,0,4,0,0,3,0,0,6,5,2] [8] Required := by
  refine priced 18 [(1,p 0x32c9283934472905962882),(1,p 0x3299283913c62904922082),(1,p 0x26990838f34529038e1882)] ?_
  decide +kernel

theorem step140589 : Forces 13 101 11 [1,8,0,4,0,0,3,0,0,6,5,2] [10] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step140590 : Forces 13 101 11 [1,8,10,4,0,0,3,0,0,6,5,2] [] Required := by
  refine priced 2 [(1,p 0x1544841c7962948)] ?_
  decide +kernel

theorem step311420 : Forces 13 101 13 [1,8,0,4,10,0,3,0,0,6,5,2] [12] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step311421 : Forces 13 101 13 [1,8,12,4,10,0,3,0,0,6,5,2] [] Required := by
  refine priced 4 [(1,p 0x55121071e398a),(2,p 0x264210)] ?_
  decide +kernel

theorem step311422 : Forces 13 101 13 [1,8,0,4,10,12,3,0,0,6,5,2] [] Required := by
  refine priced 10 [(1,p 0x194c841c420c2c418820c2),(3,p 0x1344841c18c6)] ?_
  decide +kernel

theorem step311423 : Forces 13 101 13 [1,8,0,4,10,0,3,12,0,6,5,2] [] Required := by
  refine priced 2 [(1,p 0x12948731818c6),(1,p 0x94a418c6)] ?_
  decide +kernel

theorem step439849 : Forces 13 101 16 [1,8,0,4,10,0,3,0,12,6,5,2] [15] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step439850 : Forces 13 101 16 [1,8,15,4,10,0,3,0,12,6,5,2] [] Required := by
  refine collision 1 3 8 11 23 ?_
  decide +kernel

theorem step439851 : Forces 13 101 16 [1,8,0,4,10,15,3,0,12,6,5,2] [] Required := by
  refine collision 4 6 8 12 25 ?_
  decide +kernel

theorem step439852 : Forces 13 101 16 [1,8,0,4,10,0,3,15,12,6,5,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step421380 : Forces 13 101 15 [1,8,0,4,10,0,3,0,12,6,5,2] [] Required := by
  refine splitGap ?_ step439849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439850⟩, True.intro⟩, True.intro⟩, step439851⟩, True.intro⟩, step439852⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382737 : Forces 13 101 14 [1,8,0,4,10,0,3,0,12,6,5,2] [] Required := by
  refine advance 3 5 ?_ step421380
  decide +kernel

theorem step311424 : Forces 13 101 13 [1,8,0,4,10,0,3,0,12,6,5,2] [] Required := by
  refine advance 9 12 ?_ step382737
  decide +kernel

theorem step218275 : Forces 13 101 12 [1,8,0,4,10,0,3,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step311420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step311421⟩, True.intro⟩, True.intro⟩, step311422⟩, True.intro⟩, step311423⟩, step311424⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step140591 : Forces 13 101 11 [1,8,0,4,10,0,3,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step218275
  decide +kernel

theorem step140592 : Forces 13 101 11 [1,8,0,4,0,10,3,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step140593 : Forces 13 101 11 [1,8,0,4,0,0,3,10,0,6,5,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step140594 : Forces 13 101 11 [1,8,0,4,0,0,3,0,10,6,5,2] [] Required := by
  refine priced 2 [(1,p 0x890838f2c529020c6)] ?_
  decide +kernel

theorem step79994 : Forces 13 101 10 [1,8,0,4,0,0,3,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step140589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step140590⟩, True.intro⟩, step140591⟩, step140592⟩, True.intro⟩, step140593⟩, step140594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38139 : Forces 13 101 9 [1,8,0,4,0,0,3,0,0,6,5,2] [] Required := by
  refine advance 0 2 ?_ step79994
  decide +kernel

theorem step38140 : Forces 13 101 9 [1,0,8,4,0,0,3,0,0,6,5,2] [] Required := by
  refine priced 10000 [(370,p 0x1964c41c9a239481ca3162882),(741,p 0x194c941c89e314814a3122082),(185,p 0xaa2420e3cb14a40e1882),(185,p 0x9a2420e3cb14a40e1882),(186,p 0x26890838f14a50e1882),(185,p 0x890838f14a50a1082)] ?_
  decide +kernel

theorem step79995 : Forces 13 101 10 [1,0,0,4,8,0,3,0,0,6,5,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c99062873105962882),(1,p 0x194c941c88e62863104922082),(1,p 0x9a6420e3c631438e1882)] ?_
  decide +kernel

theorem step421381 : Forces 13 101 15 [1,9,0,4,8,0,3,0,0,6,5,2] [14] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step421382 : Forces 13 101 15 [1,9,14,4,8,0,3,0,0,6,5,2] [] Required := by
  refine priced 7 [(1,p 0xca64a0e4473143988)] ?_
  decide +kernel

theorem step421383 : Forces 13 101 15 [1,9,0,4,8,14,3,0,0,6,5,2] [] Required := by
  refine priced 9 [(1,p 0x194c941c420c2c418820c2),(2,p 0x1344841c18c6)] ?_
  decide +kernel

theorem step421384 : Forces 13 101 15 [1,9,0,4,8,0,3,14,0,6,5,2] [] Required := by
  refine priced 1 [(1,p 0x12948631818c6)] ?_
  decide +kernel

theorem step439853 : Forces 13 101 16 [1,9,0,4,8,0,3,0,14,6,5,2] [15] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step439854 : Forces 13 101 16 [1,9,15,4,8,0,3,0,14,6,5,2] [] Required := by
  refine collision 2 5 8 12 27 ?_
  decide +kernel

theorem step439855 : Forces 13 101 16 [1,9,0,4,8,15,3,0,14,6,5,2] [] Required := by
  refine collision 3 6 8 12 27 ?_
  decide +kernel

theorem step447416 : Forces 13 101 17 [1,9,0,4,8,0,3,15,14,6,5,2] [16] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step447417 : Forces 13 101 17 [1,9,16,4,8,0,3,15,14,6,5,2] [] Required := by
  refine collision 1 3 8 11 25 ?_
  decide +kernel

theorem step447418 : Forces 13 101 17 [1,9,0,4,8,16,3,15,14,6,5,2] [] Required := by
  refine collision 4 7 8 12 27 ?_
  decide +kernel

theorem step439856 : Forces 13 101 16 [1,9,0,4,8,0,3,15,14,6,5,2] [] Required := by
  refine splitGap ?_ step447416 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step447417⟩, True.intro⟩, True.intro⟩, step447418⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step421385 : Forces 13 101 15 [1,9,0,4,8,0,3,0,14,6,5,2] [] Required := by
  refine splitGap ?_ step439853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step439854⟩, True.intro⟩, True.intro⟩, step439855⟩, True.intro⟩, step439856⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step382738 : Forces 13 101 14 [1,9,0,4,8,0,3,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step421381 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step421382⟩, True.intro⟩, True.intro⟩, step421383⟩, True.intro⟩, step421384⟩, step421385⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step311425 : Forces 13 101 13 [1,9,0,4,8,0,3,0,0,6,5,2] [] Required := by
  refine advance 9 12 ?_ step382738
  decide +kernel

theorem step218276 : Forces 13 101 12 [1,9,0,4,8,0,3,0,0,6,5,2] [] Required := by
  refine advance 3 5 ?_ step311425
  decide +kernel

theorem step140595 : Forces 13 101 11 [1,9,0,4,8,0,3,0,0,6,5,2] [] Required := by
  refine advance 9 11 ?_ step218276
  decide +kernel

theorem step79996 : Forces 13 101 10 [1,9,0,4,8,0,3,0,0,6,5,2] [] Required := by
  refine advance 0 2 ?_ step140595
  decide +kernel

theorem step79997 : Forces 13 101 10 [1,0,9,4,8,0,3,0,0,6,5,2] [] Required := by
  refine collision 2 4 9 12 13 ?_
  decide +kernel

theorem step79998 : Forces 13 101 10 [1,0,0,4,8,9,3,0,0,6,5,2] [] Required := by
  refine collision 3 5 5 7 12 ?_
  decide +kernel

theorem step79999 : Forces 13 101 10 [1,0,0,4,8,0,3,9,0,6,5,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step80000 : Forces 13 101 10 [1,0,0,4,8,0,3,0,9,6,5,2] [] Required := by
  refine priced 2 [(1,p 0x890838731848a1082)] ?_
  decide +kernel

theorem step38141 : Forces 13 101 9 [1,0,0,4,8,0,3,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step79995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step79996⟩, step79997⟩, True.intro⟩, True.intro⟩, step79998⟩, True.intro⟩, step79999⟩, step80000⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step38142 : Forces 13 101 9 [1,0,0,4,0,8,3,0,0,6,5,2] [] Required := by
  refine collision 5 7 9 11 11 ?_
  decide +kernel

theorem step38143 : Forces 13 101 9 [1,0,0,4,0,0,3,8,0,6,5,2] [] Required := by
  refine collision 6 8 9 11 11 ?_
  decide +kernel

theorem step38144 : Forces 13 101 9 [1,0,0,4,0,0,3,0,8,6,5,2] [] Required := by
  refine priced 2 [(1,p 0x890838f2c529048a1082)] ?_
  decide +kernel

theorem step17112 : Forces 13 101 8 [1,0,0,4,0,0,3,0,0,6,5,2] [] Required := by
  refine splitGap ?_ step38138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step38139⟩, step38140⟩, True.intro⟩, step38141⟩, step38142⟩, True.intro⟩, step38143⟩, step38144⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step7906 : Forces 13 101 7 [1,0,0,4,0,0,3,0,0,6,5,2] [] Required := by
  refine advance 10 12 ?_ step17112
  decide +kernel

theorem step3070 : Forces 13 101 6 [1,0,0,4,0,0,3,0,0,0,5,2] [] Required := by
  refine splitGap ?_ step7899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7900⟩, step7901⟩, True.intro⟩, step7902⟩, step7903⟩, True.intro⟩, step7904⟩, step7905⟩, step7906⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3071 : Forces 13 101 6 [1,0,0,0,4,0,3,0,0,0,0,2] [5] Required := by
  refine priced 18 [(1,p 0x32cb2c92839320c51e5962882),(1,p 0x32cb299283911cc51a4922082),(1,p 0x32ca6990838f18c51638e1882)] ?_
  decide +kernel

theorem step17113 : Forces 13 101 8 [1,5,0,0,4,0,3,0,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c990628f2c518828c2),(1,p 0x196594c941c88e628d24418820c2),(1,p 0x196534c841c78c628b1c318818c2)] ?_
  decide +kernel

end Pure13L101
