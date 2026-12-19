import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23894 : Forces 13 101 9 [1,2,0,0,0,0,5,0,7,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524c92839344f2c518828c2),(1,p 0x64c52499283913cd24418820c2),(1,p 0xc528990838f34b1c318818c2)] ?_
  decide +kernel

theorem step23895 : Forces 13 101 9 [1,2,8,0,0,0,5,0,7,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step53454 : Forces 13 101 10 [1,2,0,8,0,0,5,0,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step53455 : Forces 13 101 10 [1,2,9,8,0,0,5,0,7,0,6,4] [] Required := by
  refine priced 10 [(1,p 0x64c52499283913c52902946),(1,p 0x64a52499283913c52902946)] ?_
  decide +kernel

theorem step170076 : Forces 13 101 12 [1,2,0,8,9,0,5,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step170077 : Forces 13 101 12 [1,2,11,8,9,0,5,0,7,0,6,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step257711 : Forces 13 101 13 [1,2,0,8,9,11,5,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step257712 : Forces 13 101 13 [1,2,12,8,9,11,5,0,7,0,6,4] [] Required := by
  refine collision 2 4 4 6 20 ?_
  decide +kernel

theorem step257713 : Forces 13 101 13 [1,2,0,8,9,11,5,12,7,0,6,4] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step257714 : Forces 13 101 13 [1,2,0,8,9,11,5,0,7,12,6,4] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step170078 : Forces 13 101 12 [1,2,0,8,9,11,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step257711 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257712⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257713⟩, True.intro⟩, step257714⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170079 : Forces 13 101 12 [1,2,0,8,9,0,5,11,7,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step170080 : Forces 13 101 12 [1,2,0,8,9,0,5,0,7,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step104422 : Forces 13 101 11 [1,2,0,8,9,0,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step170076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170077⟩, True.intro⟩, True.intro⟩, step170078⟩, True.intro⟩, step170079⟩, True.intro⟩, step170080⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53456 : Forces 13 101 10 [1,2,0,8,9,0,5,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104422
  decide +kernel

theorem step170081 : Forces 13 101 12 [1,2,0,8,0,9,5,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step170082 : Forces 13 101 12 [1,2,11,8,0,9,5,0,7,0,6,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step257715 : Forces 13 101 13 [1,2,0,8,11,9,5,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step257716 : Forces 13 101 13 [1,2,12,8,11,9,5,0,7,0,6,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step257717 : Forces 13 101 13 [1,2,0,8,11,9,5,12,7,0,6,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step257718 : Forces 13 101 13 [1,2,0,8,11,9,5,0,7,12,6,4] [] Required := by
  refine collision 4 7 8 11 25 ?_
  decide +kernel

theorem step170083 : Forces 13 101 12 [1,2,0,8,11,9,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step257715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257716⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257717⟩, True.intro⟩, step257718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257719 : Forces 13 101 13 [1,2,0,8,0,9,5,11,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257720 : Forces 13 101 13 [1,2,12,8,0,9,5,11,7,0,6,4] [] Required := by
  refine collision 0 4 6 9 23 ?_
  decide +kernel

theorem step350769 : Forces 13 101 14 [1,2,0,8,12,9,5,11,7,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step350770 : Forces 13 101 14 [1,2,13,8,12,9,5,11,7,0,6,4] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step350771 : Forces 13 101 14 [1,2,0,8,12,9,5,11,7,13,6,4] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step257721 : Forces 13 101 13 [1,2,0,8,12,9,5,11,7,0,6,4] [] Required := by
  refine splitGap ?_ step350769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257722 : Forces 13 101 13 [1,2,0,8,0,9,5,11,7,12,6,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step170084 : Forces 13 101 12 [1,2,0,8,0,9,5,11,7,0,6,4] [] Required := by
  refine splitGap ?_ step257719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257720⟩, True.intro⟩, step257721⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257722⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257723 : Forces 13 101 13 [1,2,0,8,0,9,5,0,7,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step257724 : Forces 13 101 13 [1,2,12,8,0,9,5,0,7,11,6,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step257725 : Forces 13 101 13 [1,2,0,8,12,9,5,0,7,11,6,4] [] Required := by
  refine collision 4 6 9 12 21 ?_
  decide +kernel

theorem step257726 : Forces 13 101 13 [1,2,0,8,0,9,5,12,7,11,6,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step170085 : Forces 13 101 12 [1,2,0,8,0,9,5,0,7,11,6,4] [] Required := by
  refine splitGap ?_ step257723 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257724⟩, True.intro⟩, step257725⟩, True.intro⟩, True.intro⟩, step257726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104423 : Forces 13 101 11 [1,2,0,8,0,9,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step170081 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170082⟩, True.intro⟩, step170083⟩, True.intro⟩, True.intro⟩, step170084⟩, True.intro⟩, step170085⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53457 : Forces 13 101 10 [1,2,0,8,0,9,5,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104423
  decide +kernel

theorem step170086 : Forces 13 101 12 [1,2,0,8,0,0,5,9,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step170087 : Forces 13 101 12 [1,2,11,8,0,0,5,9,7,0,6,4] [] Required := by
  refine collision 1 4 6 9 21 ?_
  decide +kernel

theorem step170088 : Forces 13 101 12 [1,2,0,8,11,0,5,9,7,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step170089 : Forces 13 101 12 [1,2,0,8,0,11,5,9,7,0,6,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step170090 : Forces 13 101 12 [1,2,0,8,0,0,5,9,7,11,6,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step104424 : Forces 13 101 11 [1,2,0,8,0,0,5,9,7,0,6,4] [] Required := by
  refine splitGap ?_ step170086 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170087⟩, True.intro⟩, step170088⟩, step170089⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170090⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53458 : Forces 13 101 10 [1,2,0,8,0,0,5,9,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104424
  decide +kernel

theorem step170091 : Forces 13 101 12 [1,2,0,8,0,0,5,0,7,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c9a239482c518828c2),(1,p 0x4c941c89e314824418820c2),(1,p 0x4c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step170092 : Forces 13 101 12 [1,2,11,8,0,0,5,0,7,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step170093 : Forces 13 101 12 [1,2,0,8,11,0,5,0,7,9,6,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step170094 : Forces 13 101 12 [1,2,0,8,0,11,5,0,7,9,6,4] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step170095 : Forces 13 101 12 [1,2,0,8,0,0,5,11,7,9,6,4] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step104425 : Forces 13 101 11 [1,2,0,8,0,0,5,0,7,9,6,4] [] Required := by
  refine splitGap ?_ step170091 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170092⟩, True.intro⟩, step170093⟩, step170094⟩, True.intro⟩, step170095⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53459 : Forces 13 101 10 [1,2,0,8,0,0,5,0,7,9,6,4] [] Required := by
  refine advance 10 12 ?_ step104425
  decide +kernel

theorem step23896 : Forces 13 101 9 [1,2,0,8,0,0,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step53454 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53455⟩, True.intro⟩, step53456⟩, step53457⟩, True.intro⟩, step53458⟩, True.intro⟩, step53459⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53460 : Forces 13 101 10 [1,2,0,0,8,0,5,0,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step350772 : Forces 13 101 14 [1,2,9,0,8,0,5,0,7,0,6,4] [13] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step350773 : Forces 13 101 14 [1,2,9,13,8,0,5,0,7,0,6,4] [] Required := by
  refine priced 10002 [(1667,p 0xc98a49325071e398a),(3333,p 0x8420318c)] ?_
  decide +kernel

theorem step404746 : Forces 13 101 15 [1,2,9,0,8,13,5,0,7,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step404747 : Forces 13 101 15 [1,2,9,14,8,13,5,0,7,0,6,4] [] Required := by
  refine collision 0 4 4 7 26 ?_
  decide +kernel

theorem step404748 : Forces 13 101 15 [1,2,9,0,8,13,5,14,7,0,6,4] [] Required := by
  refine collision 4 6 7 9 21 ?_
  decide +kernel

theorem step404749 : Forces 13 101 15 [1,2,9,0,8,13,5,0,7,14,6,4] [] Required := by
  refine collision 4 6 8 10 21 ?_
  decide +kernel

theorem step350774 : Forces 13 101 14 [1,2,9,0,8,13,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step404746 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404747⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404748⟩, True.intro⟩, step404749⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404750 : Forces 13 101 15 [1,2,9,0,8,0,5,13,7,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462904c831478a41852082902),(1,p 0x32629244731468841842082102),(1,p 0x62943c63142908)] ?_
  decide +kernel

theorem step404751 : Forces 13 101 15 [1,2,9,14,8,0,5,13,7,0,6,4] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step432572 : Forces 13 101 16 [1,2,9,0,8,14,5,13,7,0,6,4] [15] Required := by
  refine priced 18 [(1,p 0xc98a48c52078a41852082902),(1,p 0x64c52468841842082102),(1,p 0xc5282908)] ?_
  decide +kernel

theorem step432573 : Forces 13 101 16 [1,2,9,15,8,14,5,13,7,0,6,4] [] Required := by
  refine collision 2 5 5 8 32 ?_
  decide +kernel

theorem step432574 : Forces 13 101 16 [1,2,9,0,8,14,5,13,7,15,6,4] [] Required := by
  refine collision 6 9 9 12 25 ?_
  decide +kernel

theorem step404752 : Forces 13 101 15 [1,2,9,0,8,14,5,13,7,0,6,4] [] Required := by
  refine splitGap ?_ step432572 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step432573⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step432574⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step404753 : Forces 13 101 15 [1,2,9,0,8,0,5,13,7,14,6,4] [] Required := by
  refine collision 7 9 9 11 20 ?_
  decide +kernel

theorem step350775 : Forces 13 101 14 [1,2,9,0,8,0,5,13,7,0,6,4] [] Required := by
  refine splitGap ?_ step404750 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404751⟩, True.intro⟩, step404752⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404753⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step350776 : Forces 13 101 14 [1,2,9,0,8,0,5,0,7,13,6,4] [] Required := by
  refine priced 5 [(1,p 0x264a0e3c731458841842082102),(1,p 0x8420318c)] ?_
  decide +kernel

theorem step257727 : Forces 13 101 13 [1,2,9,0,8,0,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step350772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step350773⟩, True.intro⟩, step350774⟩, True.intro⟩, step350775⟩, True.intro⟩, step350776⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170096 : Forces 13 101 12 [1,2,9,0,8,0,5,0,7,0,6,4] [] Required := by
  refine advance 0 3 ?_ step257727
  decide +kernel

theorem step104426 : Forces 13 101 11 [1,2,9,0,8,0,5,0,7,0,6,4] [] Required := by
  refine advance 1 3 ?_ step170096
  decide +kernel

theorem step53461 : Forces 13 101 10 [1,2,9,0,8,0,5,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104426
  decide +kernel

theorem step170097 : Forces 13 101 12 [1,2,0,9,8,0,5,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step170098 : Forces 13 101 12 [1,2,11,9,8,0,5,0,7,0,6,4] [] Required := by
  refine priced 10 [(1,p 0xc98a493250722398a),(1,p 0xc94a493250722398a)] ?_
  decide +kernel

theorem step257728 : Forces 13 101 13 [1,2,0,9,8,11,5,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step257729 : Forces 13 101 13 [1,2,12,9,8,11,5,0,7,0,6,4] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step257730 : Forces 13 101 13 [1,2,0,9,8,11,5,12,7,0,6,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step257731 : Forces 13 101 13 [1,2,0,9,8,11,5,0,7,12,6,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step170099 : Forces 13 101 12 [1,2,0,9,8,11,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step257728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257729⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257730⟩, True.intro⟩, step257731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170100 : Forces 13 101 12 [1,2,0,9,8,0,5,11,7,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step170101 : Forces 13 101 12 [1,2,0,9,8,0,5,0,7,11,6,4] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step104427 : Forces 13 101 11 [1,2,0,9,8,0,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step170097 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170098⟩, True.intro⟩, True.intro⟩, step170099⟩, True.intro⟩, step170100⟩, True.intro⟩, step170101⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53462 : Forces 13 101 10 [1,2,0,9,8,0,5,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104427
  decide +kernel

theorem step170102 : Forces 13 101 12 [1,2,0,0,8,9,5,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step170103 : Forces 13 101 12 [1,2,11,0,8,9,5,0,7,0,6,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step257732 : Forces 13 101 13 [1,2,0,11,8,9,5,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step257733 : Forces 13 101 13 [1,2,12,11,8,9,5,0,7,0,6,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step257734 : Forces 13 101 13 [1,2,0,11,8,9,5,12,7,0,6,4] [] Required := by
  refine collision 3 5 7 9 19 ?_
  decide +kernel

theorem step257735 : Forces 13 101 13 [1,2,0,11,8,9,5,0,7,12,6,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step170104 : Forces 13 101 12 [1,2,0,11,8,9,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step257732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257734⟩, True.intro⟩, step257735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257736 : Forces 13 101 13 [1,2,0,0,8,9,5,11,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step257737 : Forces 13 101 13 [1,2,12,0,8,9,5,11,7,0,6,4] [] Required := by
  refine collision 1 3 5 7 14 ?_
  decide +kernel

theorem step257738 : Forces 13 101 13 [1,2,0,12,8,9,5,11,7,0,6,4] [] Required := by
  refine priced 10005 [(444,p 0x326292314818a38c518528a3c718838c2),(223,p 0x19314918a40c51c528c3c718838c2)] ?_
  decide +kernel

theorem step257739 : Forces 13 101 13 [1,2,0,0,8,9,5,11,7,12,6,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step170105 : Forces 13 101 12 [1,2,0,0,8,9,5,11,7,0,6,4] [] Required := by
  refine splitGap ?_ step257736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257737⟩, step257738⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170106 : Forces 13 101 12 [1,2,0,0,8,9,5,0,7,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step104428 : Forces 13 101 11 [1,2,0,0,8,9,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step170102 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170103⟩, step170104⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170105⟩, True.intro⟩, step170106⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53463 : Forces 13 101 10 [1,2,0,0,8,9,5,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104428
  decide +kernel

theorem step170107 : Forces 13 101 12 [1,2,0,0,8,0,5,9,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step170108 : Forces 13 101 12 [1,2,11,0,8,0,5,9,7,0,6,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step170109 : Forces 13 101 12 [1,2,0,11,8,0,5,9,7,0,6,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48b520528e4c831439882c518828c2)] ?_
  decide +kernel

theorem step170110 : Forces 13 101 12 [1,2,0,0,8,11,5,9,7,0,6,4] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step170111 : Forces 13 101 12 [1,2,0,0,8,0,5,9,7,11,6,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step104429 : Forces 13 101 11 [1,2,0,0,8,0,5,9,7,0,6,4] [] Required := by
  refine splitGap ?_ step170107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170108⟩, step170109⟩, True.intro⟩, step170110⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170111⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53464 : Forces 13 101 10 [1,2,0,0,8,0,5,9,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104429
  decide +kernel

theorem step170112 : Forces 13 101 12 [1,2,0,0,8,0,5,0,7,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step170113 : Forces 13 101 12 [1,2,11,0,8,0,5,0,7,9,6,4] [] Required := by
  refine priced 10001 [(435,p 0x2a4a0e3c731458a41852082902),(435,p 0x26420e3c731458841842082102),(2173,p 0x26420e3c63142908)] ?_
  decide +kernel

theorem step170114 : Forces 13 101 12 [1,2,0,11,8,0,5,0,7,9,6,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step170115 : Forces 13 101 12 [1,2,0,0,8,11,5,0,7,9,6,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step170116 : Forces 13 101 12 [1,2,0,0,8,0,5,11,7,9,6,4] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step104430 : Forces 13 101 11 [1,2,0,0,8,0,5,0,7,9,6,4] [] Required := by
  refine splitGap ?_ step170112 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170113⟩, step170114⟩, True.intro⟩, step170115⟩, True.intro⟩, step170116⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53465 : Forces 13 101 10 [1,2,0,0,8,0,5,0,7,9,6,4] [] Required := by
  refine advance 10 12 ?_ step104430
  decide +kernel

theorem step23897 : Forces 13 101 9 [1,2,0,0,8,0,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step53460 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53461⟩, step53462⟩, True.intro⟩, step53463⟩, True.intro⟩, step53464⟩, True.intro⟩, step53465⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53466 : Forces 13 101 10 [1,2,0,0,0,8,5,0,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step53467 : Forces 13 101 10 [1,2,9,0,0,8,5,0,7,0,6,4] [] Required := by
  refine priced 8 [(1,p 0x193149264a0e21061e58841842082102),(2,p 0x529421081a2108),(1,p 0x84202108)] ?_
  decide +kernel

theorem step170117 : Forces 13 101 12 [1,2,0,9,0,8,5,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step170118 : Forces 13 101 12 [1,2,11,9,0,8,5,0,7,0,6,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step257740 : Forces 13 101 13 [1,2,0,9,11,8,5,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step257741 : Forces 13 101 13 [1,2,12,9,11,8,5,0,7,0,6,4] [] Required := by
  refine collision 0 4 4 7 24 ?_
  decide +kernel

theorem step257742 : Forces 13 101 13 [1,2,0,9,11,8,5,12,7,0,6,4] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step257743 : Forces 13 101 13 [1,2,0,9,11,8,5,0,7,12,6,4] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step170119 : Forces 13 101 12 [1,2,0,9,11,8,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step257740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257741⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257742⟩, True.intro⟩, step257743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257744 : Forces 13 101 13 [1,2,0,9,0,8,5,11,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257745 : Forces 13 101 13 [1,2,12,9,0,8,5,11,7,0,6,4] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step404754 : Forces 13 101 15 [1,2,0,9,12,8,5,11,7,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404755 : Forces 13 101 15 [1,2,14,9,12,8,5,11,7,0,6,4] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step404756 : Forces 13 101 15 [1,2,0,9,12,8,5,11,7,14,6,4] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step350777 : Forces 13 101 14 [1,2,0,9,12,8,5,11,7,0,6,4] [] Required := by
  refine splitGap ?_ step404754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404755⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404756⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257746 : Forces 13 101 13 [1,2,0,9,12,8,5,11,7,0,6,4] [] Required := by
  refine advance 5 7 ?_ step350777
  decide +kernel

theorem step257747 : Forces 13 101 13 [1,2,0,9,0,8,5,11,7,12,6,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step170120 : Forces 13 101 12 [1,2,0,9,0,8,5,11,7,0,6,4] [] Required := by
  refine splitGap ?_ step257744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257745⟩, True.intro⟩, step257746⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257748 : Forces 13 101 13 [1,2,0,9,0,8,5,0,7,11,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e25062239482c518828c2),(1,p 0x264a0e21061e314824418820c2),(1,p 0x1321071a29481c318818c2)] ?_
  decide +kernel

theorem step257749 : Forces 13 101 13 [1,2,12,9,0,8,5,0,7,11,6,4] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step257750 : Forces 13 101 13 [1,2,0,9,12,8,5,0,7,11,6,4] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step257751 : Forces 13 101 13 [1,2,0,9,0,8,5,12,7,11,6,4] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step170121 : Forces 13 101 12 [1,2,0,9,0,8,5,0,7,11,6,4] [] Required := by
  refine splitGap ?_ step257748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257749⟩, True.intro⟩, step257750⟩, True.intro⟩, True.intro⟩, step257751⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104431 : Forces 13 101 11 [1,2,0,9,0,8,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step170117 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170118⟩, True.intro⟩, step170119⟩, True.intro⟩, True.intro⟩, step170120⟩, True.intro⟩, step170121⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53468 : Forces 13 101 10 [1,2,0,9,0,8,5,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104431
  decide +kernel

theorem step170122 : Forces 13 101 12 [1,2,0,0,9,8,5,0,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step170123 : Forces 13 101 12 [1,2,11,0,9,8,5,0,7,0,6,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step257752 : Forces 13 101 13 [1,2,0,11,9,8,5,0,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step257753 : Forces 13 101 13 [1,2,12,11,9,8,5,0,7,0,6,4] [] Required := by
  refine priced 10002 [(833,p 0x3262924c941c4a0c),(834,p 0x3262924c941c420c),(833,p 0x4210)] ?_
  decide +kernel

theorem step257754 : Forces 13 101 13 [1,2,0,11,9,8,5,12,7,0,6,4] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step257755 : Forces 13 101 13 [1,2,0,11,9,8,5,0,7,12,6,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step170124 : Forces 13 101 12 [1,2,0,11,9,8,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step257752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257753⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257754⟩, True.intro⟩, step257755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257756 : Forces 13 101 13 [1,2,0,0,9,8,5,11,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step257757 : Forces 13 101 13 [1,2,12,0,9,8,5,11,7,0,6,4] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step257758 : Forces 13 101 13 [1,2,0,12,9,8,5,11,7,0,6,4] [] Required := by
  refine priced 10005 [(444,p 0x326292314818a38c518528a3c718838c2),(223,p 0x19314918a40c51c528c3c718838c2)] ?_
  decide +kernel

theorem step257759 : Forces 13 101 13 [1,2,0,0,9,8,5,11,7,12,6,4] [] Required := by
  refine collision 4 7 9 12 22 ?_
  decide +kernel

theorem step170125 : Forces 13 101 12 [1,2,0,0,9,8,5,11,7,0,6,4] [] Required := by
  refine splitGap ?_ step257756 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257757⟩, step257758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170126 : Forces 13 101 12 [1,2,0,0,9,8,5,0,7,11,6,4] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step104432 : Forces 13 101 11 [1,2,0,0,9,8,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step170122 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170123⟩, step170124⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170125⟩, True.intro⟩, step170126⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53469 : Forces 13 101 10 [1,2,0,0,9,8,5,0,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104432
  decide +kernel

theorem step170127 : Forces 13 101 12 [1,2,0,0,0,8,5,9,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step170128 : Forces 13 101 12 [1,2,11,0,0,8,5,9,7,0,6,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step257760 : Forces 13 101 13 [1,2,0,11,0,8,5,9,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257761 : Forces 13 101 13 [1,2,12,11,0,8,5,9,7,0,6,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step257762 : Forces 13 101 13 [1,2,0,11,12,8,5,9,7,0,6,4] [] Required := by
  refine priced 15 [(1,p 0x19314918a40c51c628c3c718838c2)] ?_
  decide +kernel

theorem step257763 : Forces 13 101 13 [1,2,0,11,0,8,5,9,7,12,6,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step170129 : Forces 13 101 12 [1,2,0,11,0,8,5,9,7,0,6,4] [] Required := by
  refine splitGap ?_ step257760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257761⟩, True.intro⟩, step257762⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257763⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257764 : Forces 13 101 13 [1,2,0,0,11,8,5,9,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step257765 : Forces 13 101 13 [1,2,12,0,11,8,5,9,7,0,6,4] [] Required := by
  refine collision 1 3 6 8 14 ?_
  decide +kernel

theorem step257766 : Forces 13 101 13 [1,2,0,12,11,8,5,9,7,0,6,4] [] Required := by
  refine priced 15 [(1,p 0x19314918a40c51c628c3c718838c2)] ?_
  decide +kernel

theorem step257767 : Forces 13 101 13 [1,2,0,0,11,8,5,9,7,12,6,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step170130 : Forces 13 101 12 [1,2,0,0,11,8,5,9,7,0,6,4] [] Required := by
  refine splitGap ?_ step257764 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257765⟩, step257766⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257767⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170131 : Forces 13 101 12 [1,2,0,0,0,8,5,9,7,11,6,4] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step104433 : Forces 13 101 11 [1,2,0,0,0,8,5,9,7,0,6,4] [] Required := by
  refine splitGap ?_ step170127 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170128⟩, step170129⟩, step170130⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170131⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53470 : Forces 13 101 10 [1,2,0,0,0,8,5,9,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104433
  decide +kernel

theorem step53471 : Forces 13 101 10 [1,2,0,0,0,8,5,0,7,9,6,4] [] Required := by
  refine priced 10000 [(1333,p 0x54941c420c3cd24418820c2),(667,p 0x26420e3cb1c318818c2),(667,p 0x162108)] ?_
  decide +kernel

theorem step23898 : Forces 13 101 9 [1,2,0,0,0,8,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step53466 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53467⟩, step53468⟩, step53469⟩, True.intro⟩, True.intro⟩, step53470⟩, True.intro⟩, step53471⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53472 : Forces 13 101 10 [1,2,0,0,0,0,5,8,7,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step53473 : Forces 13 101 10 [1,2,9,0,0,0,5,8,7,0,6,4] [] Required := by
  refine priced 10 [(1,p 0x19314916a40a51c9a268a41852082902),(1,p 0xa5287962108)] ?_
  decide +kernel

theorem step170132 : Forces 13 101 12 [1,2,0,9,0,0,5,8,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step170133 : Forces 13 101 12 [1,2,11,9,0,0,5,8,7,0,6,4] [] Required := by
  refine collision 2 4 6 9 20 ?_
  decide +kernel

theorem step170134 : Forces 13 101 12 [1,2,0,9,11,0,5,8,7,0,6,4] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step257768 : Forces 13 101 13 [1,2,0,9,0,11,5,8,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257769 : Forces 13 101 13 [1,2,12,9,0,11,5,8,7,0,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step404757 : Forces 13 101 15 [1,2,0,9,12,11,5,8,7,0,6,4] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step404758 : Forces 13 101 15 [1,2,14,9,12,11,5,8,7,0,6,4] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step404759 : Forces 13 101 15 [1,2,0,9,12,11,5,8,7,14,6,4] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step350778 : Forces 13 101 14 [1,2,0,9,12,11,5,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step404757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404758⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257770 : Forces 13 101 13 [1,2,0,9,12,11,5,8,7,0,6,4] [] Required := by
  refine advance 6 8 ?_ step350778
  decide +kernel

theorem step257771 : Forces 13 101 13 [1,2,0,9,0,11,5,8,7,12,6,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step170135 : Forces 13 101 12 [1,2,0,9,0,11,5,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step257768 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257769⟩, True.intro⟩, step257770⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257771⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170136 : Forces 13 101 12 [1,2,0,9,0,0,5,8,7,11,6,4] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step104434 : Forces 13 101 11 [1,2,0,9,0,0,5,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step170132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170133⟩, True.intro⟩, step170134⟩, step170135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170136⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53474 : Forces 13 101 10 [1,2,0,9,0,0,5,8,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104434
  decide +kernel

theorem step170137 : Forces 13 101 12 [1,2,0,0,9,0,5,8,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c520990628f2c518828c2),(1,p 0x64c52488e628d24418820c2),(1,p 0xc52878c628b1c318818c2)] ?_
  decide +kernel

theorem step170138 : Forces 13 101 12 [1,2,11,0,9,0,5,8,7,0,6,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step170139 : Forces 13 101 12 [1,2,0,11,9,0,5,8,7,0,6,4] [] Required := by
  refine collision 3 5 6 9 20 ?_
  decide +kernel

theorem step170140 : Forces 13 101 12 [1,2,0,0,9,11,5,8,7,0,6,4] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step170141 : Forces 13 101 12 [1,2,0,0,9,0,5,8,7,11,6,4] [] Required := by
  refine priced 18 [(1,p 0x990628f2c518828c2),(1,p 0x88e628d24418820c2),(1,p 0x78c628b1c318818c2)] ?_
  decide +kernel

theorem step104435 : Forces 13 101 11 [1,2,0,0,9,0,5,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step170137 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170138⟩, step170139⟩, True.intro⟩, step170140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170141⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53475 : Forces 13 101 10 [1,2,0,0,9,0,5,8,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104435
  decide +kernel

theorem step170142 : Forces 13 101 12 [1,2,0,0,0,9,5,8,7,0,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step170143 : Forces 13 101 12 [1,2,11,0,0,9,5,8,7,0,6,4] [] Required := by
  refine collision 1 3 6 8 13 ?_
  decide +kernel

theorem step257772 : Forces 13 101 13 [1,2,0,11,0,9,5,8,7,0,6,4] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step257773 : Forces 13 101 13 [1,2,12,11,0,9,5,8,7,0,6,4] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step257774 : Forces 13 101 13 [1,2,0,11,12,9,5,8,7,0,6,4] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e2c518828c2),(2,p 0x18c6)] ?_
  decide +kernel

theorem step257775 : Forces 13 101 13 [1,2,0,11,0,9,5,8,7,12,6,4] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step170144 : Forces 13 101 12 [1,2,0,11,0,9,5,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step257772 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257773⟩, True.intro⟩, step257774⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257775⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170145 : Forces 13 101 12 [1,2,0,0,11,9,5,8,7,0,6,4] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step170146 : Forces 13 101 12 [1,2,0,0,0,9,5,8,7,11,6,4] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step104436 : Forces 13 101 11 [1,2,0,0,0,9,5,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step170142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170143⟩, step170144⟩, step170145⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step170146⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53476 : Forces 13 101 10 [1,2,0,0,0,9,5,8,7,0,6,4] [] Required := by
  refine advance 10 12 ?_ step104436
  decide +kernel

theorem step53477 : Forces 13 101 10 [1,2,0,0,0,0,5,8,7,9,6,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step23899 : Forces 13 101 9 [1,2,0,0,0,0,5,8,7,0,6,4] [] Required := by
  refine splitGap ?_ step53472 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53473⟩, step53474⟩, step53475⟩, step53476⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53477⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53478 : Forces 13 101 10 [1,2,0,0,0,0,5,0,7,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0xc92839344f2c518828c2),(1,p 0x99283913cd24418820c2),(1,p 0x990838f34b1c318818c2)] ?_
  decide +kernel

theorem step53479 : Forces 13 101 10 [1,2,9,0,0,0,5,0,7,8,6,4] [] Required := by
  refine priced 10001 [(159,p 0x64b41c89e68a41852082902),(793,p 0x4c941c89e68841842082102),(159,p 0x4c941c79a58841842082102),(1270,p 0x4c841c79a2908),(476,p 0x162108)] ?_
  decide +kernel

theorem step53480 : Forces 13 101 10 [1,2,0,9,0,0,5,0,7,8,6,4] [] Required := by
  refine priced 10002 [(1667,p 0x54941c89e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step170147 : Forces 13 101 12 [1,2,0,0,9,0,5,0,7,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step170148 : Forces 13 101 12 [1,2,11,0,9,0,5,0,7,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step257776 : Forces 13 101 13 [1,2,0,11,9,0,5,0,7,8,6,4] [12] Required := by
  refine priced 18 [(1,p 0x324a0e4c831439882c518828c2),(1,p 0x264a0e447314318824418820c2),(1,p 0x1321071e318a1c318818c2)] ?_
  decide +kernel

theorem step257777 : Forces 13 101 13 [1,2,12,11,9,0,5,0,7,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step257778 : Forces 13 101 13 [1,2,0,11,9,12,5,0,7,8,6,4] [] Required := by
  refine collision 4 6 8 11 21 ?_
  decide +kernel

theorem step257779 : Forces 13 101 13 [1,2,0,11,9,0,5,12,7,8,6,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step170149 : Forces 13 101 12 [1,2,0,11,9,0,5,0,7,8,6,4] [] Required := by
  refine splitGap ?_ step257776 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257777⟩, True.intro⟩, True.intro⟩, step257778⟩, True.intro⟩, step257779⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step170150 : Forces 13 101 12 [1,2,0,0,9,11,5,0,7,8,6,4] [] Required := by
  refine collision 4 7 8 12 25 ?_
  decide +kernel

theorem step170151 : Forces 13 101 12 [1,2,0,0,9,0,5,11,7,8,6,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step104437 : Forces 13 101 11 [1,2,0,0,9,0,5,0,7,8,6,4] [] Required := by
  refine splitGap ?_ step170147 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step170148⟩, step170149⟩, True.intro⟩, step170150⟩, True.intro⟩, step170151⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53481 : Forces 13 101 10 [1,2,0,0,9,0,5,0,7,8,6,4] [] Required := by
  refine advance 10 12 ?_ step104437
  decide +kernel

theorem step53482 : Forces 13 101 10 [1,2,0,0,0,9,5,0,7,8,6,4] [] Required := by
  refine collision 5 7 9 11 14 ?_
  decide +kernel

theorem step53483 : Forces 13 101 10 [1,2,0,0,0,0,5,9,7,8,6,4] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step23900 : Forces 13 101 9 [1,2,0,0,0,0,5,0,7,8,6,4] [] Required := by
  refine splitGap ?_ step53478 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53479⟩, step53480⟩, step53481⟩, step53482⟩, True.intro⟩, step53483⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10883 : Forces 13 101 8 [1,2,0,0,0,0,5,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step23894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23895⟩, step23896⟩, step23897⟩, step23898⟩, True.intro⟩, step23899⟩, True.intro⟩, step23900⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
