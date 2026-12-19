import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step30639 : Forces 13 101 9 [1,0,0,4,0,7,0,0,6,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc4472905962882),(1,p 0x64c5249a641cc3c62904922082),(1,p 0xc5289a239cc34529038e1882)] ?_
  decide +kernel

theorem step119413 : Forces 13 101 11 [1,8,0,4,0,7,0,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62239482c518828c2),(1,p 0x3262924d320e61e314824418820c2),(1,p 0x62944d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step119414 : Forces 13 101 11 [1,8,10,4,0,7,0,0,6,0,2,3] [] Required := by
  refine priced 20 [(1,p 0x1931492e992730f1ca40c51852882942),(2,p 0x64c5249a641cc3462902946),(2,p 0x2239ce)] ?_
  decide +kernel

theorem step189955 : Forces 13 101 12 [1,8,0,4,10,7,0,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c82c518828c2),(1,p 0xc98a4934c839839ca24418820c2),(1,p 0xc5289a239cc1c318818c2)] ?_
  decide +kernel

theorem step189956 : Forces 13 101 12 [1,8,11,4,10,7,0,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step277704 : Forces 13 101 13 [1,8,0,4,10,7,11,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step277705 : Forces 13 101 13 [1,8,12,4,10,7,11,0,6,0,2,3] [] Required := by
  refine collision 0 3 3 6 21 ?_
  decide +kernel

theorem step277706 : Forces 13 101 13 [1,8,0,4,10,7,11,12,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step277707 : Forces 13 101 13 [1,8,0,4,10,7,11,0,6,12,2,3] [] Required := by
  refine collision 4 6 9 12 17 ?_
  decide +kernel

theorem step189957 : Forces 13 101 12 [1,8,0,4,10,7,11,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step277704 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277705⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277706⟩, True.intro⟩, step277707⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189958 : Forces 13 101 12 [1,8,0,4,10,7,0,11,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 17 ?_
  decide +kernel

theorem step189959 : Forces 13 101 12 [1,8,0,4,10,7,0,0,6,11,2,3] [] Required := by
  refine collision 4 6 8 10 17 ?_
  decide +kernel

theorem step119415 : Forces 13 101 11 [1,8,0,4,10,7,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step189955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189956⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189957⟩, step189958⟩, True.intro⟩, step189959⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189960 : Forces 13 101 12 [1,8,0,4,0,7,10,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step277708 : Forces 13 101 13 [1,8,11,4,0,7,10,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step277709 : Forces 13 101 13 [1,8,11,4,12,7,10,0,6,0,2,3] [] Required := by
  refine collision 1 3 4 6 19 ?_
  decide +kernel

theorem step362237 : Forces 13 101 14 [1,8,11,4,0,7,10,12,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x19314918a4111ca40a51852882942),(1,p 0x1931491e3148),(1,p 0x314a1a2948)] ?_
  decide +kernel

theorem step362238 : Forces 13 101 14 [1,8,11,4,13,7,10,12,6,0,2,3] [] Required := by
  refine collision 2 5 6 9 28 ?_
  decide +kernel

theorem step362239 : Forces 13 101 14 [1,8,11,4,0,7,10,12,6,13,2,3] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step277710 : Forces 13 101 13 [1,8,11,4,0,7,10,12,6,0,2,3] [] Required := by
  refine splitGap ?_ step362237 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362238⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362239⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277711 : Forces 13 101 13 [1,8,11,4,0,7,10,0,6,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189961 : Forces 13 101 12 [1,8,11,4,0,7,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step277708 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277709⟩, True.intro⟩, True.intro⟩, step277710⟩, True.intro⟩, step277711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277712 : Forces 13 101 13 [1,8,0,4,11,7,10,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step277713 : Forces 13 101 13 [1,8,12,4,11,7,10,0,6,0,2,3] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step277714 : Forces 13 101 13 [1,8,0,4,11,7,10,12,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 18 ?_
  decide +kernel

theorem step277715 : Forces 13 101 13 [1,8,0,4,11,7,10,0,6,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189962 : Forces 13 101 12 [1,8,0,4,11,7,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step277712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277713⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277714⟩, True.intro⟩, step277715⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189963 : Forces 13 101 12 [1,8,0,4,0,7,10,11,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step189964 : Forces 13 101 12 [1,8,0,4,0,7,10,0,6,11,2,3] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step119416 : Forces 13 101 11 [1,8,0,4,0,7,10,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step189960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189961⟩, True.intro⟩, step189962⟩, True.intro⟩, True.intro⟩, step189963⟩, True.intro⟩, step189964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189965 : Forces 13 101 12 [1,8,0,4,0,7,0,10,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step277716 : Forces 13 101 13 [1,8,11,4,0,7,0,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step277717 : Forces 13 101 13 [1,8,11,4,12,7,0,10,6,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step277718 : Forces 13 101 13 [1,8,11,4,0,7,12,10,6,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step277719 : Forces 13 101 13 [1,8,11,4,0,7,0,10,6,12,2,3] [] Required := by
  refine collision 1 4 8 12 23 ?_
  decide +kernel

theorem step189966 : Forces 13 101 12 [1,8,11,4,0,7,0,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step277716 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277717⟩, True.intro⟩, step277718⟩, True.intro⟩, True.intro⟩, step277719⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277720 : Forces 13 101 13 [1,8,0,4,11,7,0,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step277721 : Forces 13 101 13 [1,8,12,4,11,7,0,10,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step277722 : Forces 13 101 13 [1,8,0,4,11,7,12,10,6,0,2,3] [] Required := by
  refine collision 3 6 6 8 22 ?_
  decide +kernel

theorem step277723 : Forces 13 101 13 [1,8,0,4,11,7,0,10,6,12,2,3] [] Required := by
  refine collision 4 6 8 10 18 ?_
  decide +kernel

theorem step189967 : Forces 13 101 12 [1,8,0,4,11,7,0,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step277720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277721⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277722⟩, True.intro⟩, True.intro⟩, step277723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277724 : Forces 13 101 13 [1,8,0,4,0,7,11,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277725 : Forces 13 101 13 [1,8,12,4,0,7,11,10,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step277726 : Forces 13 101 13 [1,8,0,4,12,7,11,10,6,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step277727 : Forces 13 101 13 [1,8,0,4,0,7,11,10,6,12,2,3] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step189968 : Forces 13 101 12 [1,8,0,4,0,7,11,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step277724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277725⟩, True.intro⟩, step277726⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277727⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189969 : Forces 13 101 12 [1,8,0,4,0,7,0,10,6,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step119417 : Forces 13 101 11 [1,8,0,4,0,7,0,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step189965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189966⟩, True.intro⟩, step189967⟩, True.intro⟩, step189968⟩, True.intro⟩, True.intro⟩, step189969⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119418 : Forces 13 101 11 [1,8,0,4,0,7,0,0,6,10,2,3] [] Required := by
  refine priced 16 [(2,p 0x5d320e61e394824418820c2),(1,p 0x4cf1ce61a314824318818c2)] ?_
  decide +kernel

theorem step64876 : Forces 13 101 10 [1,8,0,4,0,7,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step119413 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119414⟩, True.intro⟩, step119415⟩, True.intro⟩, step119416⟩, step119417⟩, True.intro⟩, step119418⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30640 : Forces 13 101 9 [1,8,0,4,0,7,0,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step64876
  decide +kernel

theorem step30641 : Forces 13 101 9 [1,0,8,4,0,7,0,0,6,0,2,3] [] Required := by
  refine priced 10001 [(526,p 0x32629255324e61e314818a3122082),(263,p 0x3262924d324e61e314818a3122082),(264,p 0x3262924d320e61e314818a3122082),(263,p 0x3262924d320e61a314818a3122082),(263,p 0x19314926990730d18a4122082),(263,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step30642 : Forces 13 101 9 [1,0,0,4,8,7,0,0,6,0,2,3] [] Required := by
  refine priced 10002 [(864,p 0x32629265324e61072873906962882),(124,p 0x3262924d320e60e72873905922082),(247,p 0x1931492688e730739448a1082),(370,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step30643 : Forces 13 101 9 [1,0,0,4,0,7,8,0,6,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x3262925c941c4a0c3c72905922082),(715,p 0x3262924c941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step64877 : Forces 13 101 10 [1,0,0,4,0,7,0,8,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc4472905962882),(1,p 0x1931492641cc3c62904922082),(1,p 0x314a2239cc34529038e1882)] ?_
  decide +kernel

theorem step189970 : Forces 13 101 12 [1,9,0,4,0,7,0,8,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step189971 : Forces 13 101 12 [1,9,11,4,0,7,0,8,6,0,2,3] [] Required := by
  refine priced 10001 [(769,p 0xc98a48c520992730f1ca40c51852882942),(385,p 0x3262922d482649cc3c62902946)] ?_
  decide +kernel

theorem step189972 : Forces 13 101 12 [1,9,0,4,11,7,0,8,6,0,2,3] [] Required := by
  refine priced 10000 [(741,p 0xc98a48c520992730839439c834518828c2),(370,p 0xc98a48c520992730839439c82c418820c2)] ?_
  decide +kernel

theorem step277728 : Forces 13 101 13 [1,9,0,4,0,7,11,8,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277729 : Forces 13 101 13 [1,9,12,4,0,7,11,8,6,0,2,3] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step277730 : Forces 13 101 13 [1,9,0,4,12,7,11,8,6,0,2,3] [] Required := by
  refine collision 4 6 6 8 19 ?_
  decide +kernel

theorem step277731 : Forces 13 101 13 [1,9,0,4,0,7,11,8,6,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step189973 : Forces 13 101 12 [1,9,0,4,0,7,11,8,6,0,2,3] [] Required := by
  refine splitGap ?_ step277728 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277729⟩, True.intro⟩, step277730⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277731⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189974 : Forces 13 101 12 [1,9,0,4,0,7,0,8,6,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step119419 : Forces 13 101 11 [1,9,0,4,0,7,0,8,6,0,2,3] [] Required := by
  refine splitGap ?_ step189970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189971⟩, True.intro⟩, step189972⟩, True.intro⟩, step189973⟩, True.intro⟩, True.intro⟩, step189974⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64878 : Forces 13 101 10 [1,9,0,4,0,7,0,8,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119419
  decide +kernel

theorem step64879 : Forces 13 101 10 [1,0,9,4,0,7,0,8,6,0,2,3] [] Required := by
  refine priced 25 [(1,p 0x19314918a41324e622394818a3162882),(2,p 0x19314916a41324e61e314818a3122082),(2,p 0x1ce70a1082)] ?_
  decide +kernel

theorem step64880 : Forces 13 101 10 [1,0,0,4,9,7,0,8,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0x19314918a41324e61072873905962882)] ?_
  decide +kernel

theorem step64881 : Forces 13 101 10 [1,0,0,4,0,7,9,8,6,0,2,3] [] Required := by
  refine priced 10000 [(256,p 0x19314918a40c51c628c4c929089a3082),(770,p 0x64c5245a903c72905922082),(1025,p 0x38a1082)] ?_
  decide +kernel

theorem step64882 : Forces 13 101 10 [1,0,0,4,0,7,0,8,6,9,2,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step30644 : Forces 13 101 9 [1,0,0,4,0,7,0,8,6,0,2,3] [] Required := by
  refine splitGap ?_ step64877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64878⟩, step64879⟩, True.intro⟩, step64880⟩, True.intro⟩, step64881⟩, True.intro⟩, True.intro⟩, step64882⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30645 : Forces 13 101 9 [1,0,0,4,0,7,0,0,6,8,2,3] [] Required := by
  refine priced 10001 [(857,p 0xca641cc3c72905922082),(572,p 0x9a641cc3c62904922082),(285,p 0x89e39cc34629038a1082)] ?_
  decide +kernel

theorem step14034 : Forces 13 101 8 [1,0,0,4,0,7,0,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step30639 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30640⟩, step30641⟩, True.intro⟩, step30642⟩, True.intro⟩, step30643⟩, step30644⟩, True.intro⟩, step30645⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30646 : Forces 13 101 9 [1,0,0,4,0,0,7,0,6,0,2,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524c9283934472905962882),(1,p 0x64c52499283913c62904922082),(1,p 0xc528990838f34529038e1882)] ?_
  decide +kernel

theorem step119420 : Forces 13 101 11 [1,8,0,4,0,0,7,0,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0x32629264941c9a239482c518828c2),(1,p 0x3262924c941c89e314824418820c2),(1,p 0x62944c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step189975 : Forces 13 101 12 [1,8,10,4,0,0,7,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4d11ca40a51852882942),(1,p 0x3262924c941c89e3148),(1,p 0x62944c841c79a2948)] ?_
  decide +kernel

theorem step189976 : Forces 13 101 12 [1,8,10,4,11,0,7,0,6,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step189977 : Forces 13 101 12 [1,8,10,4,0,11,7,0,6,0,2,3] [] Required := by
  refine collision 1 3 5 7 18 ?_
  decide +kernel

theorem step189978 : Forces 13 101 12 [1,8,10,4,0,0,7,11,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 18 ?_
  decide +kernel

theorem step189979 : Forces 13 101 12 [1,8,10,4,0,0,7,0,6,11,2,3] [] Required := by
  refine collision 1 4 8 12 22 ?_
  decide +kernel

theorem step119421 : Forces 13 101 11 [1,8,10,4,0,0,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step189975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189976⟩, step189977⟩, True.intro⟩, step189978⟩, True.intro⟩, step189979⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189980 : Forces 13 101 12 [1,8,0,4,10,0,7,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step189981 : Forces 13 101 12 [1,8,11,4,10,0,7,0,6,0,2,3] [] Required := by
  refine priced 10000 [(667,p 0x193149324a0e4c83143988),(666,p 0x193149264a0e4473143188)] ?_
  decide +kernel

theorem step277732 : Forces 13 101 13 [1,8,0,4,10,11,7,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step277733 : Forces 13 101 13 [1,8,12,4,10,11,7,0,6,0,2,3] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step277734 : Forces 13 101 13 [1,8,0,4,10,11,7,12,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step277735 : Forces 13 101 13 [1,8,0,4,10,11,7,0,6,12,2,3] [] Required := by
  refine collision 3 5 9 11 14 ?_
  decide +kernel

theorem step189982 : Forces 13 101 12 [1,8,0,4,10,11,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step277732 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277733⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277734⟩, True.intro⟩, step277735⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277736 : Forces 13 101 13 [1,8,0,4,10,0,7,11,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step277737 : Forces 13 101 13 [1,8,12,4,10,0,7,11,6,0,2,3] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step277738 : Forces 13 101 13 [1,8,0,4,10,12,7,11,6,0,2,3] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520628e3c618830c2),(277,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step277739 : Forces 13 101 13 [1,8,0,4,10,0,7,11,6,12,2,3] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step189983 : Forces 13 101 12 [1,8,0,4,10,0,7,11,6,0,2,3] [] Required := by
  refine splitGap ?_ step277736 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277737⟩, True.intro⟩, True.intro⟩, step277738⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277739⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189984 : Forces 13 101 12 [1,8,0,4,10,0,7,0,6,11,2,3] [] Required := by
  refine priced 7 [(1,p 0x2e4a0e44731439882c418820c2)] ?_
  decide +kernel

theorem step119422 : Forces 13 101 11 [1,8,0,4,10,0,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step189980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189981⟩, True.intro⟩, True.intro⟩, step189982⟩, True.intro⟩, step189983⟩, True.intro⟩, step189984⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189985 : Forces 13 101 12 [1,8,0,4,0,10,7,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e25062239482c518828c2),(1,p 0x193149264a0e21061e314824418820c2),(1,p 0x18a51321071a29481c318818c2)] ?_
  decide +kernel

theorem step277740 : Forces 13 101 13 [1,8,11,4,0,10,7,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0xc98a49925071283111ca40a51852882942),(1,p 0x193149264a0e21061e3148),(1,p 0x18a51321071a2948)] ?_
  decide +kernel

theorem step277741 : Forces 13 101 13 [1,8,11,4,12,10,7,0,6,0,2,3] [] Required := by
  refine priced 41 [(2,p 0xc98a4992d071283084144208),(3,p 0x3262924c941c420c)] ?_
  decide +kernel

theorem step277742 : Forces 13 101 13 [1,8,11,4,0,10,7,12,6,0,2,3] [] Required := by
  refine collision 1 3 6 8 19 ?_
  decide +kernel

theorem step277743 : Forces 13 101 13 [1,8,11,4,0,10,7,0,6,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189986 : Forces 13 101 12 [1,8,11,4,0,10,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step277740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277741⟩, True.intro⟩, True.intro⟩, step277742⟩, True.intro⟩, step277743⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277744 : Forces 13 101 13 [1,8,0,4,11,10,7,0,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step277745 : Forces 13 101 13 [1,8,12,4,11,10,7,0,6,0,2,3] [] Required := by
  refine collision 0 3 4 6 21 ?_
  decide +kernel

theorem step277746 : Forces 13 101 13 [1,8,0,4,11,10,7,12,6,0,2,3] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step277747 : Forces 13 101 13 [1,8,0,4,11,10,7,0,6,12,2,3] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step189987 : Forces 13 101 12 [1,8,0,4,11,10,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step277744 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277745⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277746⟩, True.intro⟩, step277747⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189988 : Forces 13 101 12 [1,8,0,4,0,10,7,11,6,0,2,3] [] Required := by
  refine collision 5 7 7 9 17 ?_
  decide +kernel

theorem step189989 : Forces 13 101 12 [1,8,0,4,0,10,7,0,6,11,2,3] [] Required := by
  refine collision 5 7 8 10 17 ?_
  decide +kernel

theorem step119423 : Forces 13 101 11 [1,8,0,4,0,10,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step189985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189986⟩, True.intro⟩, step189987⟩, True.intro⟩, True.intro⟩, step189988⟩, True.intro⟩, step189989⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189990 : Forces 13 101 12 [1,8,0,4,0,0,7,10,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step189991 : Forces 13 101 12 [1,8,11,4,0,0,7,10,6,0,2,3] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step277748 : Forces 13 101 13 [1,8,0,4,11,0,7,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step277749 : Forces 13 101 13 [1,8,12,4,11,0,7,10,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step277750 : Forces 13 101 13 [1,8,0,4,11,12,7,10,6,0,2,3] [] Required := by
  refine collision 4 6 6 9 23 ?_
  decide +kernel

theorem step277751 : Forces 13 101 13 [1,8,0,4,11,0,7,10,6,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189992 : Forces 13 101 12 [1,8,0,4,11,0,7,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step277748 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277749⟩, True.intro⟩, True.intro⟩, step277750⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277751⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step277752 : Forces 13 101 13 [1,8,0,4,0,11,7,10,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277753 : Forces 13 101 13 [1,8,12,4,0,11,7,10,6,0,2,3] [] Required := by
  refine collision 2 4 7 9 16 ?_
  decide +kernel

theorem step277754 : Forces 13 101 13 [1,8,0,4,12,11,7,10,6,0,2,3] [] Required := by
  refine collision 3 5 7 9 16 ?_
  decide +kernel

theorem step277755 : Forces 13 101 13 [1,8,0,4,0,11,7,10,6,12,2,3] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step189993 : Forces 13 101 12 [1,8,0,4,0,11,7,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step277752 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277753⟩, True.intro⟩, step277754⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277755⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189994 : Forces 13 101 12 [1,8,0,4,0,0,7,10,6,11,2,3] [] Required := by
  refine collision 7 9 9 12 16 ?_
  decide +kernel

theorem step119424 : Forces 13 101 11 [1,8,0,4,0,0,7,10,6,0,2,3] [] Required := by
  refine splitGap ?_ step189990 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189991⟩, True.intro⟩, step189992⟩, step189993⟩, True.intro⟩, True.intro⟩, True.intro⟩, step189994⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119425 : Forces 13 101 11 [1,8,0,4,0,0,7,0,6,10,2,3] [] Required := by
  refine priced 10003 [(1143,p 0x64941c89e39482c418820c2),(286,p 0x4c841c79a31482c418820c2),(571,p 0x1a294a)] ?_
  decide +kernel

theorem step64883 : Forces 13 101 10 [1,8,0,4,0,0,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step119420 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step119421⟩, True.intro⟩, step119422⟩, step119423⟩, True.intro⟩, step119424⟩, True.intro⟩, step119425⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30647 : Forces 13 101 9 [1,8,0,4,0,0,7,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step64883
  decide +kernel

theorem step30648 : Forces 13 101 9 [1,0,8,4,0,0,7,0,6,0,2,3] [] Required := by
  refine priced 10000 [(263,p 0x32629264b41c9a239481ca3162882),(263,p 0x3262924c941c99e314814a3122082),(263,p 0x3262924c941c89e314814a3122082),(527,p 0x325a924c941c89a314814a3122082),(263,p 0x325a924c941c89a294814a3122082)] ?_
  decide +kernel

theorem step64884 : Forces 13 101 10 [1,0,0,4,8,0,7,0,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c99062873105962882),(1,p 0x3262924c941c88e62863104922082),(1,p 0x314a26420e3c631438e1882)] ?_
  decide +kernel

theorem step189995 : Forces 13 101 12 [1,9,0,4,8,0,7,0,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831439882c518828c2),(1,p 0x193149264a0e447314318824418820c2),(1,p 0x18a51321071e318a1c318818c2)] ?_
  decide +kernel

theorem step189996 : Forces 13 101 12 [1,9,11,4,8,0,7,0,6,0,2,3] [] Required := by
  refine priced 17 [(1,p 0x32629264b41c99262873103986),(1,p 0x193149264a0e3c73143188)] ?_
  decide +kernel

theorem step362240 : Forces 13 101 14 [1,9,0,4,8,11,7,0,6,0,2,3] [13] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a2c518828c2),(1,p 0x3262924c941c420c24418820c2),(1,p 0x314a26420e1c318818c2)] ?_
  decide +kernel

theorem step362241 : Forces 13 101 14 [1,9,13,4,8,11,7,0,6,0,2,3] [] Required := by
  refine collision 1 4 4 7 26 ?_
  decide +kernel

theorem step362242 : Forces 13 101 14 [1,9,0,4,8,11,7,13,6,0,2,3] [] Required := by
  refine collision 4 6 7 9 19 ?_
  decide +kernel

theorem step362243 : Forces 13 101 14 [1,9,0,4,8,11,7,0,6,13,2,3] [] Required := by
  refine collision 5 7 9 12 18 ?_
  decide +kernel

theorem step277756 : Forces 13 101 13 [1,9,0,4,8,11,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step362240 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step362241⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step362242⟩, True.intro⟩, step362243⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step189997 : Forces 13 101 12 [1,9,0,4,8,11,7,0,6,0,2,3] [] Required := by
  refine advance 3 5 ?_ step277756
  decide +kernel

theorem step189998 : Forces 13 101 12 [1,9,0,4,8,0,7,11,6,0,2,3] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c8314418834518828c2)] ?_
  decide +kernel

theorem step189999 : Forces 13 101 12 [1,9,0,4,8,0,7,0,6,11,2,3] [] Required := by
  refine priced 11 [(1,p 0x324a0e44731439882c418820c2),(1,p 0x26420e3c6314318824318818c2)] ?_
  decide +kernel

theorem step119426 : Forces 13 101 11 [1,9,0,4,8,0,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step189995 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step189996⟩, True.intro⟩, True.intro⟩, step189997⟩, True.intro⟩, step189998⟩, True.intro⟩, step189999⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64885 : Forces 13 101 10 [1,9,0,4,8,0,7,0,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119426
  decide +kernel

theorem step64886 : Forces 13 101 10 [1,0,9,4,8,0,7,0,6,0,2,3] [] Required := by
  refine priced 10002 [(263,p 0x193149324a0e4c8314398818c3162882),(439,p 0xc98a499250726418a1cc4162882),(351,p 0xc98a493250722398a18c4162882),(175,p 0xc98a493250722398a18c4122082),(88,p 0x64c524992838f18c5122082)] ?_
  decide +kernel

theorem step64887 : Forces 13 101 10 [1,0,0,4,8,9,7,0,6,0,2,3] [] Required := by
  refine priced 10003 [(278,p 0x19314932620e250612828941079a3082),(833,p 0x64c52499283884185922082),(278,p 0x64c524992838841848a1082),(833,p 0xa1082)] ?_
  decide +kernel

theorem step64888 : Forces 13 101 10 [1,0,0,4,8,0,7,9,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step64889 : Forces 13 101 10 [1,0,0,4,8,0,7,0,6,9,2,3] [] Required := by
  refine priced 7 [(1,p 0x5c941c88e62873105922082)] ?_
  decide +kernel

theorem step30649 : Forces 13 101 9 [1,0,0,4,8,0,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step64884 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64885⟩, step64886⟩, True.intro⟩, True.intro⟩, step64887⟩, True.intro⟩, step64888⟩, True.intro⟩, step64889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30650 : Forces 13 101 9 [1,0,0,4,0,8,7,0,6,0,2,3] [] Required := by
  refine priced 10003 [(714,p 0x3262925c941c4a0c3c72905922082),(715,p 0x3262924c941c4a0c3c72905922082)] ?_
  decide +kernel

theorem step64890 : Forces 13 101 10 [1,0,0,4,0,0,7,8,6,0,2,3] [9] Required := by
  refine priced 18 [(1,p 0x19314918a4134472905962882),(1,p 0xc98a4913c62904922082),(1,p 0x18a50f34529038e1882)] ?_
  decide +kernel

theorem step190000 : Forces 13 101 12 [1,9,0,4,0,0,7,8,6,0,2,3] [11] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step190001 : Forces 13 101 12 [1,9,11,4,0,0,7,8,6,0,2,3] [] Required := by
  refine collision 0 3 6 9 21 ?_
  decide +kernel

theorem step190002 : Forces 13 101 12 [1,9,0,4,11,0,7,8,6,0,2,3] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step277757 : Forces 13 101 13 [1,9,0,4,0,11,7,8,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step277758 : Forces 13 101 13 [1,9,12,4,0,11,7,8,6,0,2,3] [] Required := by
  refine collision 1 3 6 9 21 ?_
  decide +kernel

theorem step277759 : Forces 13 101 13 [1,9,0,4,12,11,7,8,6,0,2,3] [] Required := by
  refine priced 9998 [(556,p 0xc98a48c520628e3c618830c2),(277,p 0xc98a48c520628e34518828c2)] ?_
  decide +kernel

theorem step277760 : Forces 13 101 13 [1,9,0,4,0,11,7,8,6,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step190003 : Forces 13 101 12 [1,9,0,4,0,11,7,8,6,0,2,3] [] Required := by
  refine splitGap ?_ step277757 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step277758⟩, True.intro⟩, step277759⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277760⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step190004 : Forces 13 101 12 [1,9,0,4,0,0,7,8,6,11,2,3] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step119427 : Forces 13 101 11 [1,9,0,4,0,0,7,8,6,0,2,3] [] Required := by
  refine splitGap ?_ step190000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step190001⟩, True.intro⟩, step190002⟩, step190003⟩, True.intro⟩, True.intro⟩, True.intro⟩, step190004⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64891 : Forces 13 101 10 [1,9,0,4,0,0,7,8,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step119427
  decide +kernel

theorem step119428 : Forces 13 101 11 [1,0,9,4,0,0,7,8,6,0,2,3] [10] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a2394814a3162882),(1,p 0x32629244f18a4122082),(1,p 0x62943cd14a40e1882)] ?_
  decide +kernel

theorem step277761 : Forces 13 101 13 [1,10,9,4,0,0,7,8,6,0,2,3] [12] Required := by
  refine priced 18 [(1,p 0x64c52462904d11ca40a51852882942),(1,p 0x64c52489e3148),(1,p 0xc52879a2948)] ?_
  decide +kernel

theorem step277762 : Forces 13 101 13 [1,10,9,4,12,0,7,8,6,0,2,3] [] Required := by
  refine priced 4999 [(345,p 0x19314918a40b51c99062883103186),(86,p 0x64c5245a904473143988),(86,p 0x3262924473143988)] ?_
  decide +kernel

theorem step277763 : Forces 13 101 13 [1,10,9,4,0,12,7,8,6,0,2,3] [] Required := by
  refine collision 1 3 5 7 19 ?_
  decide +kernel

theorem step277764 : Forces 13 101 13 [1,10,9,4,0,0,7,8,6,12,2,3] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step190005 : Forces 13 101 12 [1,10,9,4,0,0,7,8,6,0,2,3] [] Required := by
  refine splitGap ?_ step277761 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277762⟩, step277763⟩, True.intro⟩, True.intro⟩, True.intro⟩, step277764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step119429 : Forces 13 101 11 [1,10,9,4,0,0,7,8,6,0,2,3] [] Required := by
  refine advance 0 2 ?_ step190005
  decide +kernel

theorem step119430 : Forces 13 101 11 [1,0,9,4,10,0,7,8,6,0,2,3] [] Required := by
  refine collision 3 5 7 9 14 ?_
  decide +kernel

theorem step119431 : Forces 13 101 11 [1,0,9,4,0,10,7,8,6,0,2,3] [] Required := by
  refine priced 9997 [(312,p 0x326292314822394818a3162882),(313,p 0x3262922d481e314814a3122082),(937,p 0x192d491a314814a3122082)] ?_
  decide +kernel

theorem step119432 : Forces 13 101 11 [1,0,9,4,0,0,7,8,6,10,2,3] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step64892 : Forces 13 101 10 [1,0,9,4,0,0,7,8,6,0,2,3] [] Required := by
  refine splitGap ?_ step119428 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step119429⟩, True.intro⟩, True.intro⟩, step119430⟩, step119431⟩, True.intro⟩, True.intro⟩, True.intro⟩, step119432⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step64893 : Forces 13 101 10 [1,0,0,4,9,0,7,8,6,0,2,3] [] Required := by
  refine priced 9 [(1,p 0xc98a48c52099062873105962882)] ?_
  decide +kernel

theorem step64894 : Forces 13 101 10 [1,0,0,4,0,9,7,8,6,0,2,3] [] Required := by
  refine priced 10000 [(256,p 0x19314918a40c51c628c4c929089a3082),(770,p 0x64c5245a903c72905922082),(1025,p 0x38a1082)] ?_
  decide +kernel

theorem step64895 : Forces 13 101 10 [1,0,0,4,0,0,7,8,6,9,2,3] [] Required := by
  refine collision 7 9 9 12 14 ?_
  decide +kernel

theorem step30651 : Forces 13 101 9 [1,0,0,4,0,0,7,8,6,0,2,3] [] Required := by
  refine splitGap ?_ step64890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step64891⟩, step64892⟩, True.intro⟩, step64893⟩, step64894⟩, True.intro⟩, True.intro⟩, True.intro⟩, step64895⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step30652 : Forces 13 101 9 [1,0,0,4,0,0,7,0,6,8,2,3] [] Required := by
  refine priced 9998 [(204,p 0xc9683934472905962882),(204,p 0xc9683934472905922082),(204,p 0xc9683913c72905922082),(408,p 0x990838f34529048e1882),(1837,p 0x10840f2c529048a1082)] ?_
  decide +kernel

theorem step14035 : Forces 13 101 8 [1,0,0,4,0,0,7,0,6,0,2,3] [] Required := by
  refine splitGap ?_ step30646 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step30647⟩, step30648⟩, True.intro⟩, step30649⟩, step30650⟩, True.intro⟩, step30651⟩, True.intro⟩, step30652⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
