import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step15650 : Forces 13 101 8 [1,5,0,3,0,0,0,4,0,0,0,2] [7] Required := by
  refine priced 18 [(1,p 0x196593128269a239482c518828c2),(1,p 0x1965925282689e314824418820c2),(1,p 0x1965325282279a29481c318818c2)] ?_
  decide +kernel

theorem step15651 : Forces 13 101 8 [1,5,7,3,0,0,0,4,0,0,0,2] [] Required := by
  refine priced 9999 [(251,p 0xcb2c9894154d118a40c51862882942),(171,p 0xcb2c9894134d118a40c51862882942),(251,p 0xcb2c94941344f14a40a51852882942),(164,p 0x6596494a09a278a520528c2944),(178,p 0x1965525282689e2948),(105,p 0x1965525282289a2948),(171,p 0x6595494a08a2314a),(181,p 0x6595494a089e314a),(101,p 0x6594c94a089e314a),(4,p 0x196494a489e314a),(177,p 0x195c94a489e314a),(321,p 0x18b5894a479a294a)] ?_
  decide +kernel

theorem step15652 : Forces 13 101 8 [1,5,0,3,7,0,0,4,0,0,0,2] [] Required := by
  refine priced 10000 [(333,p 0xcb2c989415448314418834618830c2),(667,p 0xcb2c98941544831441882c518828c2)] ?_
  decide +kernel

theorem step35070 : Forces 13 101 9 [1,5,0,3,0,7,0,4,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98941324e62239482c518828c2),(1,p 0xcb2c92941320e61e314824418820c2),(1,p 0xcb299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step35071 : Forces 13 101 9 [1,5,8,3,0,7,0,4,0,0,0,2] [] Required := by
  refine priced 10000 [(476,p 0x65964c4a099273111ca40a51852882942),(476,p 0x1965729282641cc3462902946),(953,p 0xcb299294111ce61a2948)] ?_
  decide +kernel

theorem step35072 : Forces 13 101 9 [1,5,0,3,8,7,0,4,0,0,0,2] [] Required := by
  refine priced 9997 [(417,p 0x65964c4a0a94730939441c834618830c2),(416,p 0x65964c4a0a92730839441c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step74796 : Forces 13 101 10 [1,5,0,3,0,7,8,4,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step74797 : Forces 13 101 10 [1,5,9,3,0,7,8,4,0,0,0,2] [] Required := by
  refine collision 2 4 6 8 12 ?_
  decide +kernel

theorem step74798 : Forces 13 101 10 [1,5,0,3,9,7,8,4,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 12 ?_
  decide +kernel

theorem step74799 : Forces 13 101 10 [1,5,0,3,0,7,8,4,9,0,0,2] [] Required := by
  refine priced 9996 [(270,p 0x32c98a48c520628e29462649483c618830c2),(1081,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step134638 : Forces 13 101 11 [1,5,0,3,0,7,8,4,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134639 : Forces 13 101 11 [1,5,10,3,0,7,8,4,0,9,0,2] [] Required := by
  refine collision 0 4 5 8 19 ?_
  decide +kernel

theorem step134640 : Forces 13 101 11 [1,5,0,3,10,7,8,4,0,9,0,2] [] Required := by
  refine priced 10006 [(455,p 0x64c5a8c98940c49c524c34518828c2),(909,p 0x3262d45494a04a4e24418820c2)] ?_
  decide +kernel

theorem step134641 : Forces 13 101 11 [1,5,0,3,0,7,8,4,10,9,0,2] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step134642 : Forces 13 101 11 [1,5,0,3,0,7,8,4,0,9,10,2] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step74800 : Forces 13 101 10 [1,5,0,3,0,7,8,4,0,9,0,2] [] Required := by
  refine splitGap ?_ step134638 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134639⟩, True.intro⟩, step134640⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134641⟩, True.intro⟩, step134642⟩, True.intro⟩
  decide +kernel

theorem step134643 : Forces 13 101 11 [1,5,0,3,0,7,8,4,0,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step134644 : Forces 13 101 11 [1,5,10,3,0,7,8,4,0,0,9,2] [] Required := by
  refine collision 0 4 5 8 19 ?_
  decide +kernel

theorem step134645 : Forces 13 101 11 [1,5,0,3,10,7,8,4,0,0,9,2] [] Required := by
  refine priced 16 [(1,p 0x1964a4a04a4e2c518828c2),(1,p 0x196494a04a4e2c418820c2),(3,p 0x2a4a52)] ?_
  decide +kernel

theorem step134646 : Forces 13 101 11 [1,5,0,3,0,7,8,4,10,0,9,2] [] Required := by
  refine priced 10004 [(199,p 0xc98a48c520628e2d462649483c618830c2),(50,p 0xc98a48c520628e29462649483c618830c2),(199,p 0xc98a48c520628e294626414834518828c2),(796,p 0x32529229481a314824418820c2)] ?_
  decide +kernel

theorem step134647 : Forces 13 101 11 [1,5,0,3,0,7,8,4,0,10,9,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step74801 : Forces 13 101 10 [1,5,0,3,0,7,8,4,0,0,9,2] [] Required := by
  refine splitGap ?_ step134643 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134644⟩, True.intro⟩, step134645⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134646⟩, step134647⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35073 : Forces 13 101 9 [1,5,0,3,0,7,8,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step74796 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74797⟩, True.intro⟩, step74798⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74799⟩, step74800⟩, step74801⟩, True.intro⟩
  decide +kernel

theorem step35074 : Forces 13 101 9 [1,5,0,3,0,7,0,4,8,0,0,2] [] Required := by
  refine priced 10001 [(769,p 0x659314918a41524e622394834518828c2),(193,p 0x659314914a41324e61a314824418820c2),(192,p 0x659294914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step74802 : Forces 13 101 10 [1,5,0,3,0,7,0,4,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74803 : Forces 13 101 10 [1,5,9,3,0,7,0,4,0,8,0,2] [] Required := by
  refine priced 10000 [(270,p 0x3262d464c4a0a94731120a40e51862883142),(271,p 0x3262d464c4a099273111ca40a51852882942),(810,p 0x64c5a8a94941320e61a3148)] ?_
  decide +kernel

theorem step74804 : Forces 13 101 10 [1,5,0,3,9,7,0,4,0,8,0,2] [] Required := by
  refine priced 9998 [(167,p 0x3262d464c4a0c94730939449c834618830c2),(666,p 0x3262d464c4a0a92730839441c834618830c2)] ?_
  decide +kernel

theorem step134648 : Forces 13 101 11 [1,5,0,3,0,7,9,4,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134649 : Forces 13 101 11 [1,5,10,3,0,7,9,4,0,8,0,2] [] Required := by
  refine collision 2 4 6 8 13 ?_
  decide +kernel

theorem step134650 : Forces 13 101 11 [1,5,0,3,10,7,9,4,0,8,0,2] [] Required := by
  refine collision 3 5 6 8 13 ?_
  decide +kernel

theorem step134651 : Forces 13 101 11 [1,5,0,3,0,7,9,4,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step134652 : Forces 13 101 11 [1,5,0,3,0,7,9,4,0,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step74805 : Forces 13 101 10 [1,5,0,3,0,7,9,4,0,8,0,2] [] Required := by
  refine splitGap ?_ step134648 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134649⟩, True.intro⟩, step134650⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134651⟩, True.intro⟩, step134652⟩, True.intro⟩
  decide +kernel

theorem step74806 : Forces 13 101 10 [1,5,0,3,0,7,0,4,9,8,0,2] [] Required := by
  refine priced 10001 [(667,p 0x3262d4316918b41524e622394834518828c2),(133,p 0x3262d4316918b41524e62239482c418820c2),(400,p 0x3262d4316916b41320e61a314824418820c2)] ?_
  decide +kernel

theorem step134653 : Forces 13 101 11 [1,5,0,3,0,7,0,4,0,8,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step134654 : Forces 13 101 11 [1,5,10,3,0,7,0,4,0,8,9,2] [] Required := by
  refine collision 0 4 9 12 19 ?_
  decide +kernel

theorem step134655 : Forces 13 101 11 [1,5,0,3,10,7,0,4,0,8,9,2] [] Required := by
  refine collision 4 6 9 11 17 ?_
  decide +kernel

theorem step134656 : Forces 13 101 11 [1,5,0,3,0,7,10,4,0,8,9,2] [] Required := by
  refine collision 5 7 9 11 17 ?_
  decide +kernel

theorem step134657 : Forces 13 101 11 [1,5,0,3,0,7,0,4,10,8,9,2] [] Required := by
  refine priced 17 [(1,p 0x1524e622394834518828c2),(1,p 0x1324e61e31482c418820c2)] ?_
  decide +kernel

theorem step74807 : Forces 13 101 10 [1,5,0,3,0,7,0,4,0,8,9,2] [] Required := by
  refine splitGap ?_ step134653 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134654⟩, True.intro⟩, step134655⟩, True.intro⟩, step134656⟩, True.intro⟩, step134657⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step35075 : Forces 13 101 9 [1,5,0,3,0,7,0,4,0,8,0,2] [] Required := by
  refine splitGap ?_ step74802 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74803⟩, True.intro⟩, step74804⟩, True.intro⟩, step74805⟩, True.intro⟩, step74806⟩, True.intro⟩, step74807⟩, True.intro⟩
  decide +kernel

theorem step74808 : Forces 13 101 10 [1,5,0,3,0,7,0,4,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step74809 : Forces 13 101 10 [1,5,9,3,0,7,0,4,0,0,8,2] [] Required := by
  refine priced 3 [(1,p 0x3299294111ce61a2948)] ?_
  decide +kernel

theorem step74810 : Forces 13 101 10 [1,5,0,3,9,7,0,4,0,0,8,2] [] Required := by
  refine priced 10006 [(313,p 0x1964c4a0a92730839441c834618830c2),(312,p 0x1964c4a0a92730839441c834518828c2),(313,p 0x1964b4a0992730839441c834518828c2),(312,p 0x2a4a52)] ?_
  decide +kernel

theorem step210966 : Forces 13 101 12 [1,5,0,3,0,7,9,4,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step210967 : Forces 13 101 12 [1,5,11,3,0,7,9,4,0,0,8,2] [] Required := by
  refine collision 0 4 5 8 20 ?_
  decide +kernel

theorem step210968 : Forces 13 101 12 [1,5,0,3,11,7,9,4,0,0,8,2] [] Required := by
  refine priced 10003 [(526,p 0x32c98940a49c4a4c34518828c2),(527,p 0x1964a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step303547 : Forces 13 101 13 [1,5,0,3,0,7,9,4,11,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303548 : Forces 13 101 13 [1,5,12,3,0,7,9,4,11,0,8,2] [] Required := by
  refine collision 2 4 7 9 15 ?_
  decide +kernel

theorem step303549 : Forces 13 101 13 [1,5,0,3,12,7,9,4,11,0,8,2] [] Required := by
  refine collision 3 5 7 9 15 ?_
  decide +kernel

theorem step303550 : Forces 13 101 13 [1,5,0,3,0,7,9,4,11,12,8,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step210969 : Forces 13 101 12 [1,5,0,3,0,7,9,4,11,0,8,2] [] Required := by
  refine splitGap ?_ step303547 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303548⟩, True.intro⟩, step303549⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303550⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303551 : Forces 13 101 13 [1,5,0,3,0,7,9,4,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step303552 : Forces 13 101 13 [1,5,12,3,0,7,9,4,0,11,8,2] [] Required := by
  refine collision 0 4 9 12 21 ?_
  decide +kernel

theorem step303553 : Forces 13 101 13 [1,5,0,3,12,7,9,4,0,11,8,2] [] Required := by
  refine collision 4 6 9 11 19 ?_
  decide +kernel

theorem step303554 : Forces 13 101 13 [1,5,0,3,0,7,9,4,12,11,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step210970 : Forces 13 101 12 [1,5,0,3,0,7,9,4,0,11,8,2] [] Required := by
  refine splitGap ?_ step303551 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303552⟩, True.intro⟩, step303553⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303554⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134658 : Forces 13 101 11 [1,5,0,3,0,7,9,4,0,0,8,2] [] Required := by
  refine splitGap ?_ step210966 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210967⟩, True.intro⟩, step210968⟩, True.intro⟩, True.intro⟩, True.intro⟩, step210969⟩, step210970⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74811 : Forces 13 101 10 [1,5,0,3,0,7,9,4,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step134658
  decide +kernel

theorem step210971 : Forces 13 101 12 [1,5,0,3,0,7,0,4,9,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210972 : Forces 13 101 12 [1,5,11,3,0,7,0,4,9,0,8,2] [] Required := by
  refine priced 10002 [(380,p 0xc98a48c520a92731120a40c51862883142),(126,p 0x32629231482649cc3462902946),(1013,p 0x19294914a41320e61a3148)] ?_
  decide +kernel

theorem step210973 : Forces 13 101 12 [1,5,0,3,11,7,0,4,9,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step303555 : Forces 13 101 13 [1,5,0,3,0,7,11,4,9,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step303556 : Forces 13 101 13 [1,5,12,3,0,7,11,4,9,0,8,2] [] Required := by
  refine collision 2 4 6 8 15 ?_
  decide +kernel

theorem step303557 : Forces 13 101 13 [1,5,0,3,12,7,11,4,9,0,8,2] [] Required := by
  refine collision 3 5 6 8 15 ?_
  decide +kernel

theorem step303558 : Forces 13 101 13 [1,5,0,3,0,7,11,4,9,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step210974 : Forces 13 101 12 [1,5,0,3,0,7,11,4,9,0,8,2] [] Required := by
  refine splitGap ?_ step303555 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303556⟩, True.intro⟩, step303557⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303558⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210975 : Forces 13 101 12 [1,5,0,3,0,7,0,4,9,11,8,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622394834518828c2),(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step134659 : Forces 13 101 11 [1,5,0,3,0,7,0,4,9,0,8,2] [] Required := by
  refine splitGap ?_ step210971 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210972⟩, True.intro⟩, step210973⟩, True.intro⟩, step210974⟩, True.intro⟩, True.intro⟩, step210975⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74812 : Forces 13 101 10 [1,5,0,3,0,7,0,4,9,0,8,2] [] Required := by
  refine advance 10 12 ?_ step134659
  decide +kernel

theorem step210976 : Forces 13 101 12 [1,5,0,3,0,7,0,4,0,9,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step210977 : Forces 13 101 12 [1,5,11,3,0,7,0,4,0,9,8,2] [] Required := by
  refine collision 1 4 9 12 19 ?_
  decide +kernel

theorem step210978 : Forces 13 101 12 [1,5,0,3,11,7,0,4,0,9,8,2] [] Required := by
  refine priced 10004 [(217,p 0x64c4a0a94730939441c834618830c2),(435,p 0x64c4a0a92730839441c834618830c2),(218,p 0x64c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step303559 : Forces 13 101 13 [1,5,0,3,0,7,11,4,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step303560 : Forces 13 101 13 [1,5,12,3,0,7,11,4,0,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step303561 : Forces 13 101 13 [1,5,0,3,12,7,11,4,0,9,8,2] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step303562 : Forces 13 101 13 [1,5,0,3,0,7,11,4,12,9,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e394824418820c2)] ?_
  decide +kernel

theorem step210979 : Forces 13 101 12 [1,5,0,3,0,7,11,4,0,9,8,2] [] Required := by
  refine splitGap ?_ step303559 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303560⟩, True.intro⟩, step303561⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303562⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210980 : Forces 13 101 12 [1,5,0,3,0,7,0,4,11,9,8,2] [] Required := by
  refine priced 16 [(1,p 0x1524e622414834518828c2),(1,p 0x1320e61a314824418820c2)] ?_
  decide +kernel

theorem step134660 : Forces 13 101 11 [1,5,0,3,0,7,0,4,0,9,8,2] [] Required := by
  refine splitGap ?_ step210976 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210977⟩, True.intro⟩, step210978⟩, True.intro⟩, step210979⟩, True.intro⟩, step210980⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74813 : Forces 13 101 10 [1,5,0,3,0,7,0,4,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step134660
  decide +kernel

theorem step35076 : Forces 13 101 9 [1,5,0,3,0,7,0,4,0,0,8,2] [] Required := by
  refine splitGap ?_ step74808 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74809⟩, True.intro⟩, step74810⟩, True.intro⟩, step74811⟩, True.intro⟩, step74812⟩, step74813⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15653 : Forces 13 101 8 [1,5,0,3,0,7,0,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step35070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35071⟩, True.intro⟩, step35072⟩, True.intro⟩, step35073⟩, True.intro⟩, step35074⟩, step35075⟩, step35076⟩, True.intro⟩
  decide +kernel

theorem step35077 : Forces 13 101 9 [1,5,0,3,0,0,7,4,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step35078 : Forces 13 101 9 [1,5,8,3,0,0,7,4,0,0,0,2] [] Required := by
  refine collision 2 4 6 8 11 ?_
  decide +kernel

theorem step35079 : Forces 13 101 9 [1,5,0,3,8,0,7,4,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 11 ?_
  decide +kernel

theorem step74814 : Forces 13 101 10 [1,5,0,3,0,8,7,4,0,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x65964c4a04a4e25262239482c518828c2),(1,p 0x32cb24a5025271e314824418820c2),(1,p 0x1965325281a29481c318818c2)] ?_
  decide +kernel

theorem step74815 : Forces 13 101 10 [1,5,9,3,0,8,7,4,0,0,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step74816 : Forces 13 101 10 [1,5,0,3,9,8,7,4,0,0,0,2] [] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c2c518828c2),(1,p 0x6596494a04a4e24418820c2),(1,p 0x32ca64a501c318818c2)] ?_
  decide +kernel

theorem step74817 : Forces 13 101 10 [1,5,0,3,0,8,7,4,9,0,0,2] [] Required := by
  refine priced 9996 [(270,p 0x32c98a48c520628e29462649483c618830c2),(1081,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step134661 : Forces 13 101 11 [1,5,0,3,0,8,7,4,0,9,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134662 : Forces 13 101 11 [1,5,10,3,0,8,7,4,0,9,0,2] [] Required := by
  refine collision 0 4 5 8 19 ?_
  decide +kernel

theorem step134663 : Forces 13 101 11 [1,5,0,3,10,8,7,4,0,9,0,2] [] Required := by
  refine priced 10006 [(455,p 0x64c5a8c98940c49c524c34518828c2),(909,p 0x3262d45494a04a4e24418820c2)] ?_
  decide +kernel

theorem step134664 : Forces 13 101 11 [1,5,0,3,0,8,7,4,10,9,0,2] [] Required := by
  refine collision 5 8 8 10 19 ?_
  decide +kernel

theorem step134665 : Forces 13 101 11 [1,5,0,3,0,8,7,4,0,9,10,2] [] Required := by
  refine collision 5 8 9 11 19 ?_
  decide +kernel

theorem step74818 : Forces 13 101 10 [1,5,0,3,0,8,7,4,0,9,0,2] [] Required := by
  refine splitGap ?_ step134661 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134662⟩, True.intro⟩, step134663⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134664⟩, True.intro⟩, step134665⟩, True.intro⟩
  decide +kernel

theorem step74819 : Forces 13 101 10 [1,5,0,3,0,8,7,4,0,0,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step35080 : Forces 13 101 9 [1,5,0,3,0,8,7,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step74814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74815⟩, True.intro⟩, step74816⟩, True.intro⟩, True.intro⟩, True.intro⟩, step74817⟩, step74818⟩, step74819⟩, True.intro⟩
  decide +kernel

theorem step35081 : Forces 13 101 9 [1,5,0,3,0,0,7,4,8,0,0,2] [] Required := by
  refine priced 10003 [(201,p 0x659314918a40c51caa649483c618830c2),(482,p 0x659314918a40a51c9a239482c518828c2),(160,p 0x659314914a40a51c99e39482c418820c2),(322,p 0x1964a524896294824418820c2)] ?_
  decide +kernel

theorem step74820 : Forces 13 101 10 [1,5,0,3,0,0,7,4,0,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step74821 : Forces 13 101 10 [1,5,9,3,0,0,7,4,0,8,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0524e54f1ca40c51852882942),(2,p 0x3262d44c94a079a2948)] ?_
  decide +kernel

theorem step74822 : Forces 13 101 10 [1,5,0,3,9,0,7,4,0,8,0,2] [] Required := by
  refine priced 10000 [(270,p 0x3262d464c4a0524e448314418834518828c2),(541,p 0x3262d464c4a0524e44831441882c518828c2),(270,p 0x3262d464a4a04a4e44831441882c518828c2)] ?_
  decide +kernel

theorem step134666 : Forces 13 101 11 [1,5,0,3,0,9,7,4,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step134667 : Forces 13 101 11 [1,5,10,3,0,9,7,4,0,8,0,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step134668 : Forces 13 101 11 [1,5,0,3,10,9,7,4,0,8,0,2] [] Required := by
  refine priced 10006 [(455,p 0x64c5a8c98940c49c524c34518828c2),(909,p 0x3262d45494a04a4e24418820c2)] ?_
  decide +kernel

theorem step134669 : Forces 13 101 11 [1,5,0,3,0,9,7,4,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step134670 : Forces 13 101 11 [1,5,0,3,0,9,7,4,0,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step74823 : Forces 13 101 10 [1,5,0,3,0,9,7,4,0,8,0,2] [] Required := by
  refine splitGap ?_ step134666 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134667⟩, True.intro⟩, step134668⟩, True.intro⟩, True.intro⟩, True.intro⟩, step134669⟩, True.intro⟩, step134670⟩, True.intro⟩
  decide +kernel

theorem step74824 : Forces 13 101 10 [1,5,0,3,0,0,7,4,9,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step74825 : Forces 13 101 10 [1,5,0,3,0,0,7,4,0,8,9,2] [] Required := by
  refine collision 6 8 10 12 11 ?_
  decide +kernel

theorem step35082 : Forces 13 101 9 [1,5,0,3,0,0,7,4,0,8,0,2] [] Required := by
  refine splitGap ?_ step74820 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74821⟩, True.intro⟩, step74822⟩, step74823⟩, True.intro⟩, True.intro⟩, step74824⟩, True.intro⟩, step74825⟩, True.intro⟩
  decide +kernel

theorem step74826 : Forces 13 101 10 [1,5,0,3,0,0,7,4,0,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step74827 : Forces 13 101 10 [1,5,9,3,0,0,7,4,0,0,8,2] [] Required := by
  refine priced 3 [(1,p 0x194c94a079a2948)] ?_
  decide +kernel

theorem step74828 : Forces 13 101 10 [1,5,0,3,9,0,7,4,0,0,8,2] [] Required := by
  refine priced 10004 [(132,p 0x1964c4a0624e4c8314418834518828c2),(394,p 0x1964b4a0524e4c8314418834518828c2),(132,p 0x1964b4a0524e44831439882c518828c2),(395,p 0x1964a4a0524e44831439882c518828c2),(526,p 0x5294)] ?_
  decide +kernel

theorem step303563 : Forces 13 101 13 [1,5,0,3,0,9,7,4,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step303564 : Forces 13 101 13 [1,5,12,3,0,9,7,4,0,0,8,2] [] Required := by
  refine collision 1 4 5 8 20 ?_
  decide +kernel

theorem step303565 : Forces 13 101 13 [1,5,0,3,12,9,7,4,0,0,8,2] [] Required := by
  refine priced 10001 [(811,p 0x32c98940a49c4a4c34518828c2),(270,p 0x195494a04a4e2c418820c2)] ?_
  decide +kernel

theorem step303566 : Forces 13 101 13 [1,5,0,3,0,9,7,4,12,0,8,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step303567 : Forces 13 101 13 [1,5,0,3,0,9,7,4,0,12,8,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step210981 : Forces 13 101 12 [1,5,0,3,0,9,7,4,0,0,8,2] [] Required := by
  refine splitGap ?_ step303563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303564⟩, True.intro⟩, step303565⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303566⟩, step303567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134671 : Forces 13 101 11 [1,5,0,3,0,9,7,4,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step210981
  decide +kernel

theorem step74829 : Forces 13 101 10 [1,5,0,3,0,9,7,4,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step134671
  decide +kernel

theorem step74830 : Forces 13 101 10 [1,5,0,3,0,0,7,4,9,0,8,2] [] Required := by
  refine priced 9999 [(833,p 0x19314918a40b51c9a241482c518828c2),(139,p 0x64a524896294824418820c2),(278,p 0xa528896294824418820c2),(417,p 0x318c)] ?_
  decide +kernel

theorem step303568 : Forces 13 101 13 [1,5,0,3,0,0,7,4,0,9,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step303569 : Forces 13 101 13 [1,5,12,3,0,0,7,4,0,9,8,2] [] Required := by
  refine collision 1 3 9 11 17 ?_
  decide +kernel

theorem step377140 : Forces 13 101 14 [1,5,0,3,12,0,7,4,0,9,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step377141 : Forces 13 101 14 [1,5,13,3,12,0,7,4,0,9,8,2] [] Required := by
  refine collision 0 3 9 12 19 ?_
  decide +kernel

theorem step418269 : Forces 13 101 15 [1,5,0,3,12,13,7,4,0,9,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step418270 : Forces 13 101 15 [1,5,14,3,12,13,7,4,0,9,8,2] [] Required := by
  refine collision 1 3 9 12 19 ?_
  decide +kernel

theorem step418271 : Forces 13 101 15 [1,5,0,3,12,13,7,4,14,9,8,2] [] Required := by
  refine collision 3 7 7 11 35 ?_
  decide +kernel

theorem step377142 : Forces 13 101 14 [1,5,0,3,12,13,7,4,0,9,8,2] [] Required := by
  refine splitGap ?_ step418269 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step418270⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step418271⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step377143 : Forces 13 101 14 [1,5,0,3,12,0,7,4,13,9,8,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step303570 : Forces 13 101 13 [1,5,0,3,12,0,7,4,0,9,8,2] [] Required := by
  refine splitGap ?_ step377140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377141⟩, True.intro⟩, True.intro⟩, step377142⟩, True.intro⟩, True.intro⟩, step377143⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303571 : Forces 13 101 13 [1,5,0,3,0,12,7,4,0,9,8,2] [] Required := by
  refine collision 5 7 9 12 19 ?_
  decide +kernel

theorem step303572 : Forces 13 101 13 [1,5,0,3,0,0,7,4,12,9,8,2] [] Required := by
  refine priced 10001 [(471,p 0x9a2414834518828c2),(117,p 0x89e39482c518820c2),(118,p 0x89e39482c418820c2),(235,p 0x89e314824418820c2),(353,p 0x89a314824418820c2)] ?_
  decide +kernel

theorem step210982 : Forces 13 101 12 [1,5,0,3,0,0,7,4,0,9,8,2] [] Required := by
  refine splitGap ?_ step303568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303569⟩, True.intro⟩, step303570⟩, step303571⟩, True.intro⟩, True.intro⟩, step303572⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134672 : Forces 13 101 11 [1,5,0,3,0,0,7,4,0,9,8,2] [] Required := by
  refine advance 6 8 ?_ step210982
  decide +kernel

theorem step74831 : Forces 13 101 10 [1,5,0,3,0,0,7,4,0,9,8,2] [] Required := by
  refine advance 10 12 ?_ step134672
  decide +kernel

theorem step35083 : Forces 13 101 9 [1,5,0,3,0,0,7,4,0,0,8,2] [] Required := by
  refine splitGap ?_ step74826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74827⟩, True.intro⟩, step74828⟩, step74829⟩, True.intro⟩, True.intro⟩, step74830⟩, step74831⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15654 : Forces 13 101 8 [1,5,0,3,0,0,7,4,0,0,0,2] [] Required := by
  refine splitGap ?_ step35077 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35078⟩, True.intro⟩, step35079⟩, step35080⟩, True.intro⟩, True.intro⟩, step35081⟩, step35082⟩, step35083⟩, True.intro⟩
  decide +kernel

theorem step35084 : Forces 13 101 9 [1,5,0,3,0,0,0,4,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb262923148269a239482c518828c2),(1,p 0x65931492689e314824418820c2),(1,p 0x19314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step35085 : Forces 13 101 9 [1,5,8,3,0,0,0,4,7,0,0,2] [] Required := by
  refine collision 2 4 7 9 11 ?_
  decide +kernel

theorem step35086 : Forces 13 101 9 [1,5,0,3,8,0,0,4,7,0,0,2] [] Required := by
  refine collision 3 5 7 9 11 ?_
  decide +kernel

theorem step35087 : Forces 13 101 9 [1,5,0,3,0,8,0,4,7,0,0,2] [] Required := by
  refine priced 10001 [(769,p 0x659314918a41524e622394834518828c2),(193,p 0x659314914a41324e61a314824418820c2),(192,p 0x659294914a41324e61a314824418820c2)] ?_
  decide +kernel

theorem step35088 : Forces 13 101 9 [1,5,0,3,0,0,8,4,7,0,0,2] [] Required := by
  refine priced 10003 [(201,p 0x659314918a40c51caa649483c618830c2),(482,p 0x659314918a40a51c9a239482c518828c2),(160,p 0x659314914a40a51c99e39482c418820c2),(322,p 0x1964a524896294824418820c2)] ?_
  decide +kernel

theorem step35089 : Forces 13 101 9 [1,5,0,3,0,0,0,4,7,8,0,2] [] Required := by
  refine priced 10000 [(667,p 0x64c5a862d23168269a239482c518828c2),(666,p 0x3262d431692689e314824418820c2)] ?_
  decide +kernel

theorem step74832 : Forces 13 101 10 [1,5,0,3,0,0,0,4,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x3262923148269a239482c518828c2),(1,p 0x1931492689e314824418820c2),(1,p 0x314a2279a29481c318818c2)] ?_
  decide +kernel

theorem step74833 : Forces 13 101 10 [1,5,9,3,0,0,0,4,7,0,8,2] [] Required := by
  refine priced 4 [(1,p 0x1929492279a2948),(1,p 0x79a294a)] ?_
  decide +kernel

theorem step74834 : Forces 13 101 10 [1,5,0,3,9,0,0,4,7,0,8,2] [] Required := by
  refine priced 9 [(1,p 0x19314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step303573 : Forces 13 101 13 [1,5,0,3,0,9,0,4,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step303574 : Forces 13 101 13 [1,5,12,3,0,9,0,4,7,0,8,2] [] Required := by
  refine priced 10001 [(667,p 0xc98a48c520a9273111ca40c51852882942),(666,p 0x19294914a41320e61a3148)] ?_
  decide +kernel

theorem step303575 : Forces 13 101 13 [1,5,0,3,12,9,0,4,7,0,8,2] [] Required := by
  refine priced 9 [(1,p 0xc98a48c520992730839439c82c518828c2)] ?_
  decide +kernel

theorem step377144 : Forces 13 101 14 [1,5,0,3,0,9,12,4,7,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step377145 : Forces 13 101 14 [1,5,13,3,0,9,12,4,7,0,8,2] [] Required := by
  refine collision 2 4 6 8 16 ?_
  decide +kernel

theorem step377146 : Forces 13 101 14 [1,5,0,3,13,9,12,4,7,0,8,2] [] Required := by
  refine collision 3 5 6 8 16 ?_
  decide +kernel

theorem step377147 : Forces 13 101 14 [1,5,0,3,0,9,12,4,7,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step303576 : Forces 13 101 13 [1,5,0,3,0,9,12,4,7,0,8,2] [] Required := by
  refine splitGap ?_ step377144 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377145⟩, True.intro⟩, step377146⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step377147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303577 : Forces 13 101 13 [1,5,0,3,0,9,0,4,7,12,8,2] [] Required := by
  refine priced 10000 [(667,p 0x1324e62239482c518828c2),(666,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step210983 : Forces 13 101 12 [1,5,0,3,0,9,0,4,7,0,8,2] [] Required := by
  refine splitGap ?_ step303573 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303574⟩, True.intro⟩, step303575⟩, True.intro⟩, step303576⟩, True.intro⟩, True.intro⟩, step303577⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134673 : Forces 13 101 11 [1,5,0,3,0,9,0,4,7,0,8,2] [] Required := by
  refine advance 7 9 ?_ step210983
  decide +kernel

theorem step74835 : Forces 13 101 10 [1,5,0,3,0,9,0,4,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step134673
  decide +kernel

theorem step74836 : Forces 13 101 10 [1,5,0,3,0,0,9,4,7,0,8,2] [] Required := by
  refine priced 10002 [(940,p 0x19314918a40a51c9a239482c518828c2),(86,p 0xc94a48a52089a294824418820c2),(171,p 0xa528896294824418820c2),(683,p 0x318c)] ?_
  decide +kernel

theorem step74837 : Forces 13 101 10 [1,5,0,3,0,0,0,4,7,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x269a239482c518828c2),(1,p 0x2689e314824418820c2),(1,p 0x2279a29481c318818c2)] ?_
  decide +kernel

theorem step35090 : Forces 13 101 9 [1,5,0,3,0,0,0,4,7,0,8,2] [] Required := by
  refine splitGap ?_ step74832 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step74833⟩, True.intro⟩, step74834⟩, step74835⟩, step74836⟩, True.intro⟩, True.intro⟩, step74837⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step15655 : Forces 13 101 8 [1,5,0,3,0,0,0,4,7,0,0,2] [] Required := by
  refine splitGap ?_ step35084 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35085⟩, True.intro⟩, step35086⟩, step35087⟩, step35088⟩, True.intro⟩, True.intro⟩, step35089⟩, step35090⟩, True.intro⟩
  decide +kernel

end Pure13L101
