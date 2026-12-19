import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step4113 : Forces 13 101 7 [1,2,0,0,0,0,4,0,0,0,5,0] [6] Required := by
  refine priced 18 [(1,p 0x64c62ccb2c92839344f2c518828c2),(1,p 0x64c62ccb299283913cd24418820c2),(1,p 0x64c62cca6990838f34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step4114 : Forces 13 101 7 [1,2,6,0,0,0,4,0,0,0,5,0] [] Required := by
  refine priced 10001 [(10,p 0x32631665964c41c9a678e41852082902),(98,p 0x32631665954941c8a278e41852082902),(188,p 0x32631665954941c8a268a41842082102),(532,p 0x32631665954941c8a258a41842082102),(99,p 0x3263166574c941c8a258a41842082102),(187,p 0x3263166574c941c89e58a41842082102),(346,p 0x19318b32ba64a0e44f2c520c2104),(88,p 0x19318b32ba64a0e44f2c420c2104),(99,p 0x19318b32ba6420e44f2c420c2104),(20,p 0xc98c5994d121071e394a),(118,p 0x32631625291a294a),(3540,p 0x6318)] ?_
  decide +kernel

theorem step4115 : Forces 13 101 7 [1,2,0,6,0,0,4,0,0,0,5,0] [] Required := by
  refine priced 10004 [(455,p 0x32631665964a41c9a241482c518828c2),(227,p 0x32631665954941c89e39482c518820c2),(227,p 0x32631665954941c89e394824418820c2),(455,p 0x3263166574c841c89a314824418820c2),(2727,p 0x6318)] ?_
  decide +kernel

theorem step4116 : Forces 13 101 7 [1,2,0,0,6,0,4,0,0,0,5,0] [] Required := by
  refine priced 10003 [(45,p 0x32631665964b41ca9262913c718838c2),(537,p 0x3263166595cb41c990628f2c518828c2),(313,p 0x32631665954941c890628f2c518828c2),(112,p 0x3263166574c841c78e628b1c318818c2),(67,p 0x32631665544841c78e628b1c318818c2),(313,p 0x3263165d544841c78c62891c318818c2),(67,p 0x3263165d344841c78c62891c318818c2)] ?_
  decide +kernel

theorem step4117 : Forces 13 101 7 [1,2,0,0,0,6,4,0,0,0,5,0] [] Required := by
  refine priced 10008 [(136,p 0x32631665964c41c620c55344818840c2),(108,p 0x32631665954941c4a0c44f24418820c2),(948,p 0x3263166594c941c420c3cd24418820c2),(217,p 0x3263166554c841c420c3cb1c318818c2),(27,p 0x19318b329a6420e34b1c318818c2),(109,p 0x19318b329a2420e34b1c318818c2),(54,p 0x3263165d344841c314a1c318818c2)] ?_
  decide +kernel

theorem step4118 : Forces 13 101 7 [1,2,0,0,0,0,4,6,0,0,5,0] [] Required := by
  refine priced 10004 [(556,p 0x32631665931281693934512c518828c2),(185,p 0x32631665729281293913cb24418820c2),(370,p 0x32631665325281293913cb24418820c2),(556,p 0x19318b32992940f34b1c318818c2)] ?_
  decide +kernel

theorem step4119 : Forces 13 101 7 [1,2,0,0,0,0,4,0,6,0,5,0] [] Required := by
  refine priced 10003 [(513,p 0x32631664c524b9483934cf2c518828c2),(513,p 0x32631664c52499283913cd24418820c2),(85,p 0x32631664c52499283913cb24418820c2),(257,p 0x32631664c524992838f3cb24418820c2),(85,p 0x3263165ca524992838f3c91c318818c2)] ?_
  decide +kernel

theorem step4120 : Forces 13 101 7 [1,2,0,0,0,0,4,0,0,6,5,0] [] Required := by
  refine priced 10004 [(556,p 0x326316318a32c96839344f2c518828c2),(555,p 0x326316318a2e99083913cd24418820c2),(556,p 0x326316318a2a890838f34b1c318818c2)] ?_
  decide +kernel

theorem step10285 : Forces 13 101 8 [1,2,0,0,0,0,4,0,0,0,5,6] [7] Required := by
  refine priced 18 [(1,p 0xcb2c92839344f2c518828c2),(1,p 0xcb299283913cd24418820c2),(1,p 0xca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step10286 : Forces 13 101 8 [1,2,7,0,0,0,4,0,0,0,5,6] [] Required := by
  refine priced 5 [(1,p 0x6574c941c89e58841842082102)] ?_
  decide +kernel

theorem step21885 : Forces 13 101 9 [1,2,0,7,0,0,4,0,0,0,5,6] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step21886 : Forces 13 101 9 [1,2,8,7,0,0,4,0,0,0,5,6] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step21887 : Forces 13 101 9 [1,2,0,7,8,0,4,0,0,0,5,6] [] Required := by
  refine priced 10002 [(641,p 0x32cae520e4c831441882c518828c2),(385,p 0x32caa4a0e44731439882c518828c2),(128,p 0x32ca64a0e447314398824418820c2)] ?_
  decide +kernel

theorem step21888 : Forces 13 101 9 [1,2,0,7,0,8,4,0,0,0,5,6] [] Required := by
  refine priced 6 [(1,p 0x32baa4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step49547 : Forces 13 101 10 [1,2,0,7,0,0,4,8,0,0,5,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step49548 : Forces 13 101 10 [1,2,9,7,0,0,4,8,0,0,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49549 : Forces 13 101 10 [1,2,0,7,9,0,4,8,0,0,5,6] [] Required := by
  refine priced 9999 [(444,p 0x1964c4a0524e4c831441882c518828c2),(223,p 0x1964b4a0524e44831441882c518828c2),(222,p 0x1964a4a04a4e44831441882c518828c2),(222,p 0x1964a4a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step49550 : Forces 13 101 10 [1,2,0,7,0,9,4,8,0,0,5,6] [] Required := by
  refine priced 10005 [(455,p 0x1964c4a05a4e252622414834518828c2),(909,p 0xcae4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step49551 : Forces 13 101 10 [1,2,0,7,0,0,4,8,9,0,5,6] [] Required := by
  refine priced 9 [(1,p 0x19314916a40a51c99e39482c518828c2)] ?_
  decide +kernel

theorem step100219 : Forces 13 101 11 [1,2,0,7,0,0,4,8,0,9,5,6] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step100220 : Forces 13 101 11 [1,2,10,7,0,0,4,8,0,9,5,6] [] Required := by
  refine collision 0 4 9 12 20 ?_
  decide +kernel

theorem step100221 : Forces 13 101 11 [1,2,0,7,10,0,4,8,0,9,5,6] [] Required := by
  refine priced 28 [(1,p 0x64c4a05a4e4c8314418834518828c2),(1,p 0x64b4a0524e44831441882c518828c2),(1,p 0x64a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step100222 : Forces 13 101 11 [1,2,0,7,0,10,4,8,0,9,5,6] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step100223 : Forces 13 101 11 [1,2,0,7,0,0,4,8,10,9,5,6] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step49552 : Forces 13 101 10 [1,2,0,7,0,0,4,8,0,9,5,6] [] Required := by
  refine splitGap ?_ step100219 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100220⟩, True.intro⟩, step100221⟩, step100222⟩, True.intro⟩, True.intro⟩, step100223⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21889 : Forces 13 101 9 [1,2,0,7,0,0,4,8,0,0,5,6] [] Required := by
  refine splitGap ?_ step49547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49548⟩, True.intro⟩, step49549⟩, step49550⟩, True.intro⟩, True.intro⟩, step49551⟩, step49552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21890 : Forces 13 101 9 [1,2,0,7,0,0,4,0,8,0,5,6] [] Required := by
  refine priced 16 [(1,p 0x3262925ca41c99e39482c518828c2),(1,p 0x32629254941c99e39482c418820c2)] ?_
  decide +kernel

theorem step49553 : Forces 13 101 10 [1,2,0,7,0,0,4,0,0,8,5,6] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step49554 : Forces 13 101 10 [1,2,9,7,0,0,4,0,0,8,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49555 : Forces 13 101 10 [1,2,0,7,9,0,4,0,0,8,5,6] [] Required := by
  refine priced 9 [(1,p 0xcae520e44831439882c518828c2)] ?_
  decide +kernel

theorem step49556 : Forces 13 101 10 [1,2,0,7,0,9,4,0,0,8,5,6] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step49557 : Forces 13 101 10 [1,2,0,7,0,0,4,9,0,8,5,6] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step49558 : Forces 13 101 10 [1,2,0,7,0,0,4,0,9,8,5,6] [] Required := by
  refine priced 10003 [(714,p 0x5ca41c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step21891 : Forces 13 101 9 [1,2,0,7,0,0,4,0,0,8,5,6] [] Required := by
  refine splitGap ?_ step49553 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49554⟩, True.intro⟩, step49555⟩, step49556⟩, True.intro⟩, step49557⟩, step49558⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10287 : Forces 13 101 8 [1,2,0,7,0,0,4,0,0,0,5,6] [] Required := by
  refine splitGap ?_ step21885 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21886⟩, True.intro⟩, step21887⟩, step21888⟩, True.intro⟩, step21889⟩, step21890⟩, step21891⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21892 : Forces 13 101 9 [1,2,0,0,7,0,4,0,0,0,5,6] [8] Required := by
  refine priced 18 [(1,p 0x65964941c990628f2c518828c2),(1,p 0x6594c941c88e628d24418820c2),(1,p 0x6534c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step21893 : Forces 13 101 9 [1,2,8,0,7,0,4,0,0,0,5,6] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step21894 : Forces 13 101 9 [1,2,0,8,7,0,4,0,0,0,5,6] [] Required := by
  refine priced 10002 [(641,p 0x32cae520e4c831441882c518828c2),(385,p 0x32caa4a0e44731439882c518828c2),(128,p 0x32ca64a0e447314398824418820c2)] ?_
  decide +kernel

theorem step21895 : Forces 13 101 9 [1,2,0,0,7,8,4,0,0,0,5,6] [] Required := by
  refine priced 9999 [(444,p 0x32cb25a0e29061282913c718838c2),(223,p 0xcae990838d1c318818c2),(889,p 0xcaa990838b1c318818c2)] ?_
  decide +kernel

theorem step49559 : Forces 13 101 10 [1,2,0,0,7,0,4,8,0,0,5,6] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c990628f2c518828c2),(1,p 0x32c92940949c88e628d24418820c2),(1,p 0x194c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step49560 : Forces 13 101 10 [1,2,9,0,7,0,4,8,0,0,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49561 : Forces 13 101 10 [1,2,0,9,7,0,4,8,0,0,5,6] [] Required := by
  refine priced 9999 [(444,p 0x1964c4a0524e4c831441882c518828c2),(223,p 0x1964b4a0524e44831441882c518828c2),(222,p 0x1964a4a04a4e44831441882c518828c2),(222,p 0x1964a4a04a4e44731439882c518828c2)] ?_
  decide +kernel

theorem step49562 : Forces 13 101 10 [1,2,0,0,7,9,4,8,0,0,5,6] [] Required := by
  refine priced 10006 [(556,p 0x1964c4a05a4e292612929134618830c2),(1111,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step49563 : Forces 13 101 10 [1,2,0,0,7,0,4,8,9,0,5,6] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step49564 : Forces 13 101 10 [1,2,0,0,7,0,4,8,0,9,5,6] [] Required := by
  refine priced 9999 [(833,p 0xc96940b49c990628f2c518828c2),(834,p 0x94a478c628b1c318818c2)] ?_
  decide +kernel

theorem step21896 : Forces 13 101 9 [1,2,0,0,7,0,4,8,0,0,5,6] [] Required := by
  refine splitGap ?_ step49559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49560⟩, step49561⟩, True.intro⟩, step49562⟩, True.intro⟩, True.intro⟩, step49563⟩, step49564⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49565 : Forces 13 101 10 [1,2,0,0,7,0,4,0,8,0,5,6] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step49566 : Forces 13 101 10 [1,2,9,0,7,0,4,0,8,0,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49567 : Forces 13 101 10 [1,2,0,9,7,0,4,0,8,0,5,6] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step100224 : Forces 13 101 11 [1,2,0,0,7,9,4,0,8,0,5,6] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step100225 : Forces 13 101 11 [1,2,10,0,7,9,4,0,8,0,5,6] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step100226 : Forces 13 101 11 [1,2,0,10,7,9,4,0,8,0,5,6] [] Required := by
  refine priced 9997 [(256,p 0xc98a4992d071483094144a083c718838c2),(1026,p 0x3262924c941c420c24418820c2),(769,p 0xa5284210)] ?_
  decide +kernel

theorem step100227 : Forces 13 101 11 [1,2,0,0,7,9,4,10,8,0,5,6] [] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step100228 : Forces 13 101 11 [1,2,0,0,7,9,4,0,8,10,5,6] [] Required := by
  refine priced 3 [(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step49568 : Forces 13 101 10 [1,2,0,0,7,9,4,0,8,0,5,6] [] Required := by
  refine splitGap ?_ step100224 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100225⟩, step100226⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100227⟩, True.intro⟩, step100228⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49569 : Forces 13 101 10 [1,2,0,0,7,0,4,9,8,0,5,6] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step49570 : Forces 13 101 10 [1,2,0,0,7,0,4,0,8,9,5,6] [] Required := by
  refine priced 10000 [(833,p 0x5ca41c890628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step21897 : Forces 13 101 9 [1,2,0,0,7,0,4,0,8,0,5,6] [] Required := by
  refine splitGap ?_ step49565 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49566⟩, step49567⟩, True.intro⟩, step49568⟩, True.intro⟩, step49569⟩, True.intro⟩, step49570⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49571 : Forces 13 101 10 [1,2,0,0,7,0,4,0,0,8,5,6] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step49572 : Forces 13 101 10 [1,2,9,0,7,0,4,0,0,8,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49573 : Forces 13 101 10 [1,2,0,9,7,0,4,0,0,8,5,6] [] Required := by
  refine priced 9 [(1,p 0xcae520e44831439882c518828c2)] ?_
  decide +kernel

theorem step49574 : Forces 13 101 10 [1,2,0,0,7,9,4,0,0,8,5,6] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step49575 : Forces 13 101 10 [1,2,0,0,7,0,4,9,0,8,5,6] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step49576 : Forces 13 101 10 [1,2,0,0,7,0,4,0,9,8,5,6] [] Required := by
  refine priced 10000 [(833,p 0x5ca41c890628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step21898 : Forces 13 101 9 [1,2,0,0,7,0,4,0,0,8,5,6] [] Required := by
  refine splitGap ?_ step49571 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49572⟩, step49573⟩, True.intro⟩, step49574⟩, True.intro⟩, step49575⟩, step49576⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10288 : Forces 13 101 8 [1,2,0,0,7,0,4,0,0,0,5,6] [] Required := by
  refine splitGap ?_ step21892 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21893⟩, step21894⟩, True.intro⟩, step21895⟩, True.intro⟩, step21896⟩, step21897⟩, step21898⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10289 : Forces 13 101 8 [1,2,0,0,0,7,4,0,0,0,5,6] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step10290 : Forces 13 101 8 [1,2,0,0,0,0,4,7,0,0,5,6] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step21899 : Forces 13 101 9 [1,2,0,0,0,0,4,0,7,0,5,6] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step21900 : Forces 13 101 9 [1,2,8,0,0,0,4,0,7,0,5,6] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step21901 : Forces 13 101 9 [1,2,0,8,0,0,4,0,7,0,5,6] [] Required := by
  refine priced 16 [(1,p 0x3262925ca41c99e39482c518828c2),(1,p 0x32629254941c99e39482c418820c2)] ?_
  decide +kernel

theorem step49577 : Forces 13 101 10 [1,2,0,0,8,0,4,0,7,0,5,6] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step49578 : Forces 13 101 10 [1,2,9,0,8,0,4,0,7,0,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49579 : Forces 13 101 10 [1,2,0,9,8,0,4,0,7,0,5,6] [] Required := by
  refine priced 9999 [(833,p 0x1931492e520e4c831439882c518828c2),(278,p 0x1931492a4a0e44731439882c518828c2),(556,p 0xa528318c)] ?_
  decide +kernel

theorem step100229 : Forces 13 101 11 [1,2,0,0,8,9,4,0,7,0,5,6] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step100230 : Forces 13 101 11 [1,2,10,0,8,9,4,0,7,0,5,6] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step100231 : Forces 13 101 11 [1,2,0,10,8,9,4,0,7,0,5,6] [] Required := by
  refine priced 9997 [(256,p 0xc98a4992d071483094144a083c718838c2),(1026,p 0x3262924c941c420c24418820c2),(769,p 0xa5284210)] ?_
  decide +kernel

theorem step100232 : Forces 13 101 11 [1,2,0,0,8,9,4,10,7,0,5,6] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step100233 : Forces 13 101 11 [1,2,0,0,8,9,4,0,7,10,5,6] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step49580 : Forces 13 101 10 [1,2,0,0,8,9,4,0,7,0,5,6] [] Required := by
  refine splitGap ?_ step100229 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100230⟩, step100231⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100232⟩, True.intro⟩, step100233⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49581 : Forces 13 101 10 [1,2,0,0,8,0,4,9,7,0,5,6] [] Required := by
  refine priced 10 [(1,p 0x19314918a40a51c992628f2c518828c2)] ?_
  decide +kernel

theorem step49582 : Forces 13 101 10 [1,2,0,0,8,0,4,0,7,9,5,6] [] Required := by
  refine priced 10000 [(833,p 0x5ca41c890628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step21902 : Forces 13 101 9 [1,2,0,0,8,0,4,0,7,0,5,6] [] Required := by
  refine splitGap ?_ step49577 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49578⟩, step49579⟩, True.intro⟩, step49580⟩, True.intro⟩, step49581⟩, True.intro⟩, step49582⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49583 : Forces 13 101 10 [1,2,0,0,0,8,4,0,7,0,5,6] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step49584 : Forces 13 101 10 [1,2,9,0,0,8,4,0,7,0,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49585 : Forces 13 101 10 [1,2,0,9,0,8,4,0,7,0,5,6] [] Required := by
  refine priced 10003 [(476,p 0x1931492a4a0e25061e39482c518828c2),(953,p 0x1931492a4a0e25061e394824418820c2)] ?_
  decide +kernel

theorem step100234 : Forces 13 101 11 [1,2,0,0,9,8,4,0,7,0,5,6] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step100235 : Forces 13 101 11 [1,2,10,0,9,8,4,0,7,0,5,6] [] Required := by
  refine collision 1 3 5 7 12 ?_
  decide +kernel

theorem step100236 : Forces 13 101 11 [1,2,0,10,9,8,4,0,7,0,5,6] [] Required := by
  refine priced 9997 [(256,p 0xc98a4992d071483094144a083c718838c2),(1026,p 0x3262924c941c420c24418820c2),(769,p 0xa5284210)] ?_
  decide +kernel

theorem step100237 : Forces 13 101 11 [1,2,0,0,9,8,4,10,7,0,5,6] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step100238 : Forces 13 101 11 [1,2,0,0,9,8,4,0,7,10,5,6] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step49586 : Forces 13 101 10 [1,2,0,0,9,8,4,0,7,0,5,6] [] Required := by
  refine splitGap ?_ step100234 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100235⟩, step100236⟩, True.intro⟩, True.intro⟩, True.intro⟩, step100237⟩, True.intro⟩, step100238⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49587 : Forces 13 101 10 [1,2,0,0,0,8,4,9,7,0,5,6] [] Required := by
  refine priced 6 [(1,p 0x64b524529044d24418820c2)] ?_
  decide +kernel

theorem step49588 : Forces 13 101 10 [1,2,0,0,0,8,4,0,7,9,5,6] [] Required := by
  refine priced 9999 [(370,p 0x54941c4a0c44f24418820c2),(1111,p 0x4c941c420c3cd24418820c2),(371,p 0x4c841c420c3cb1c318818c2),(370,p 0x294a)] ?_
  decide +kernel

theorem step21903 : Forces 13 101 9 [1,2,0,0,0,8,4,0,7,0,5,6] [] Required := by
  refine splitGap ?_ step49583 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49584⟩, step49585⟩, step49586⟩, True.intro⟩, True.intro⟩, step49587⟩, True.intro⟩, step49588⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21904 : Forces 13 101 9 [1,2,0,0,0,0,4,8,7,0,5,6] [] Required := by
  refine priced 33 [(1,p 0x326292314818a3954cf2c518828c2),(2,p 0x19314918a41344f2c518828c2),(2,p 0x14a50f2c91c318818c2)] ?_
  decide +kernel

theorem step21905 : Forces 13 101 9 [1,2,0,0,0,0,4,0,7,8,5,6] [] Required := by
  refine priced 10003 [(278,p 0xc98839344f2c518828c2),(1111,p 0x99283913cd24418820c2),(278,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step10291 : Forces 13 101 8 [1,2,0,0,0,0,4,0,7,0,5,6] [] Required := by
  refine splitGap ?_ step21899 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21900⟩, step21901⟩, step21902⟩, step21903⟩, True.intro⟩, step21904⟩, True.intro⟩, step21905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21906 : Forces 13 101 9 [1,2,0,0,0,0,4,0,0,7,5,6] [8] Required := by
  refine priced 18 [(1,p 0x32c92839344f2c518828c2),(1,p 0x3299283913cd24418820c2),(1,p 0x26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step21907 : Forces 13 101 9 [1,2,8,0,0,0,4,0,0,7,5,6] [] Required := by
  refine collision 0 3 10 12 11 ?_
  decide +kernel

theorem step49589 : Forces 13 101 10 [1,2,0,8,0,0,4,0,0,7,5,6] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step49590 : Forces 13 101 10 [1,2,9,8,0,0,4,0,0,7,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step100239 : Forces 13 101 11 [1,2,0,8,9,0,4,0,0,7,5,6] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e4c831439882c518828c2),(1,p 0xca64a0e447314318824418820c2),(1,p 0x4d321071e318a1c318818c2)] ?_
  decide +kernel

theorem step100240 : Forces 13 101 11 [1,2,10,8,9,0,4,0,0,7,5,6] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step349064 : Forces 13 101 14 [1,2,0,8,9,10,4,0,0,7,5,6] [13] Required := by
  refine priced 18 [(1,p 0x32c928389418420a2c518828c2),(1,p 0x194c941c420c24418820c2),(1,p 0x9a6420e1c318818c2)] ?_
  decide +kernel

theorem step349065 : Forces 13 101 14 [1,2,13,8,9,10,4,0,0,7,5,6] [] Required := by
  refine collision 1 4 4 7 23 ?_
  decide +kernel

theorem step349066 : Forces 13 101 14 [1,2,0,8,9,10,4,13,0,7,5,6] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step349067 : Forces 13 101 14 [1,2,0,8,9,10,4,0,13,7,5,6] [] Required := by
  refine collision 3 7 8 12 31 ?_
  decide +kernel

theorem step253144 : Forces 13 101 13 [1,2,0,8,9,10,4,0,0,7,5,6] [] Required := by
  refine splitGap ?_ step349064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step349065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step349066⟩, step349067⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165753 : Forces 13 101 12 [1,2,0,8,9,10,4,0,0,7,5,6] [] Required := by
  refine advance 9 11 ?_ step253144
  decide +kernel

theorem step100241 : Forces 13 101 11 [1,2,0,8,9,10,4,0,0,7,5,6] [] Required := by
  refine advance 10 12 ?_ step165753
  decide +kernel

theorem step100242 : Forces 13 101 11 [1,2,0,8,9,0,4,10,0,7,5,6] [] Required := by
  refine priced 9 [(1,p 0x64b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step100243 : Forces 13 101 11 [1,2,0,8,9,0,4,0,10,7,5,6] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step49591 : Forces 13 101 10 [1,2,0,8,9,0,4,0,0,7,5,6] [] Required := by
  refine splitGap ?_ step100239 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100240⟩, True.intro⟩, True.intro⟩, step100241⟩, True.intro⟩, step100242⟩, step100243⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100244 : Forces 13 101 11 [1,2,0,8,0,9,4,0,0,7,5,6] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step100245 : Forces 13 101 11 [1,2,10,8,0,9,4,0,0,7,5,6] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step100246 : Forces 13 101 11 [1,2,0,8,10,9,4,0,0,7,5,6] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step100247 : Forces 13 101 11 [1,2,0,8,0,9,4,10,0,7,5,6] [] Required := by
  refine priced 10002 [(1667,p 0x2e525025271e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step100248 : Forces 13 101 11 [1,2,0,8,0,9,4,0,10,7,5,6] [] Required := by
  refine priced 6 [(1,p 0x2a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step49592 : Forces 13 101 10 [1,2,0,8,0,9,4,0,0,7,5,6] [] Required := by
  refine splitGap ?_ step100244 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100245⟩, True.intro⟩, step100246⟩, True.intro⟩, True.intro⟩, step100247⟩, step100248⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step100249 : Forces 13 101 11 [1,2,0,8,0,0,4,9,0,7,5,6] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step100250 : Forces 13 101 11 [1,2,10,8,0,0,4,9,0,7,5,6] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step100251 : Forces 13 101 11 [1,2,0,8,10,0,4,9,0,7,5,6] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step100252 : Forces 13 101 11 [1,2,0,8,0,10,4,9,0,7,5,6] [] Required := by
  refine priced 10002 [(1667,p 0x2e525025271e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step100253 : Forces 13 101 11 [1,2,0,8,0,0,4,9,10,7,5,6] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step49593 : Forces 13 101 10 [1,2,0,8,0,0,4,9,0,7,5,6] [] Required := by
  refine splitGap ?_ step100249 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step100250⟩, True.intro⟩, step100251⟩, step100252⟩, True.intro⟩, True.intro⟩, step100253⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49594 : Forces 13 101 10 [1,2,0,8,0,0,4,0,9,7,5,6] [] Required := by
  refine priced 10003 [(714,p 0x5ca41c89e39482c518820c2),(715,p 0x54941c89e394824418820c2)] ?_
  decide +kernel

theorem step21908 : Forces 13 101 9 [1,2,0,8,0,0,4,0,0,7,5,6] [] Required := by
  refine splitGap ?_ step49589 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49590⟩, True.intro⟩, step49591⟩, step49592⟩, True.intro⟩, step49593⟩, step49594⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step49595 : Forces 13 101 10 [1,2,0,0,8,0,4,0,0,7,5,6] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step49596 : Forces 13 101 10 [1,2,9,0,8,0,4,0,0,7,5,6] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step49597 : Forces 13 101 10 [1,2,0,9,8,0,4,0,0,7,5,6] [] Required := by
  refine priced 10000 [(476,p 0xcae520e4c831439882c518828c2),(476,p 0xcae520e44831439882c518828c2),(477,p 0x55121071e398a1c318818c2)] ?_
  decide +kernel

theorem step49598 : Forces 13 101 10 [1,2,0,0,8,9,4,0,0,7,5,6] [] Required := by
  refine priced 10000 [(3333,p 0x2a890838b1c318818c2),(3334,p 0x4c84202108)] ?_
  decide +kernel

theorem step49599 : Forces 13 101 10 [1,2,0,0,8,0,4,9,0,7,5,6] [] Required := by
  refine priced 9999 [(833,p 0xc96940b49c990628f2c518828c2),(834,p 0x94a478c628b1c318818c2)] ?_
  decide +kernel

theorem step49600 : Forces 13 101 10 [1,2,0,0,8,0,4,0,9,7,5,6] [] Required := by
  refine priced 10000 [(833,p 0x5ca41c890628f2c518828c2),(834,p 0x4c841c78e628b1c318818c2)] ?_
  decide +kernel

theorem step21909 : Forces 13 101 9 [1,2,0,0,8,0,4,0,0,7,5,6] [] Required := by
  refine splitGap ?_ step49595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step49596⟩, step49597⟩, True.intro⟩, step49598⟩, True.intro⟩, step49599⟩, step49600⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21910 : Forces 13 101 9 [1,2,0,0,0,8,4,0,0,7,5,6] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step21911 : Forces 13 101 9 [1,2,0,0,0,0,4,8,0,7,5,6] [] Required := by
  refine collision 6 8 9 11 12 ?_
  decide +kernel

theorem step21912 : Forces 13 101 9 [1,2,0,0,0,0,4,0,8,7,5,6] [] Required := by
  refine priced 10003 [(278,p 0xc98839344f2c518828c2),(1111,p 0x99283913cd24418820c2),(278,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step10292 : Forces 13 101 8 [1,2,0,0,0,0,4,0,0,7,5,6] [] Required := by
  refine splitGap ?_ step21906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21907⟩, step21908⟩, step21909⟩, step21910⟩, True.intro⟩, step21911⟩, step21912⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step4121 : Forces 13 101 7 [1,2,0,0,0,0,4,0,0,0,5,6] [] Required := by
  refine splitGap ?_ step10285 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10286⟩, step10287⟩, step10288⟩, step10289⟩, True.intro⟩, step10290⟩, step10291⟩, step10292⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1460 : Forces 13 101 6 [1,2,0,0,0,0,4,0,0,0,5,0] [] Required := by
  refine splitGap ?_ step4113 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step4114⟩, step4115⟩, step4116⟩, step4117⟩, True.intro⟩, step4118⟩, step4119⟩, step4120⟩, True.intro⟩, step4121⟩
  decide +kernel

theorem step4122 : Forces 13 101 7 [1,2,0,0,0,0,4,0,0,0,0,5] [6] Required := by
  refine priced 18 [(1,p 0x32cb2c92839344f2c518828c2),(1,p 0x32cb299283913cd24418820c2),(1,p 0x32ca6990838f34b1c318818c2)] ?_
  decide +kernel

theorem step4123 : Forces 13 101 7 [1,2,6,0,0,0,4,0,0,0,0,5] [] Required := by
  refine priced 9999 [(370,p 0x1965954a41c9a268a41852082902),(1111,p 0x196574c941c89e58a41842082102),(1112,p 0x1955321081a294a)] ?_
  decide +kernel

end Pure13L101
