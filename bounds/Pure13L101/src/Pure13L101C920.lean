import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32986 : Forces 13 101 9 [1,3,0,0,7,0,0,5,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb26292314826990628f2c518828c2),(1,p 0x65931492688e628d24418820c2),(1,p 0x19314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step32987 : Forces 13 101 9 [1,3,8,0,7,0,0,5,6,0,0,2] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step32988 : Forces 13 101 9 [1,3,0,8,7,0,0,5,6,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x659314918a4134c831439882c518828c2)] ?_
  decide +kernel

theorem step70763 : Forces 13 101 10 [1,3,0,0,7,8,0,5,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e610728f2c518828c2),(1,p 0x32c98a49320e60e728d24418820c2),(1,p 0x64c52888e730b1c318818c2)] ?_
  decide +kernel

theorem step70764 : Forces 13 101 10 [1,3,9,0,7,8,0,5,6,0,0,2] [] Required := by
  refine priced 40 [(3,p 0x32c98a48c520a92730939478c41862083102),(1,p 0xc94a50739c2108),(6,p 0x64a52839ce),(1,p 0x325294)] ?_
  decide +kernel

theorem step70765 : Forces 13 101 10 [1,3,0,9,7,8,0,5,6,0,0,2] [] Required := by
  refine priced 9997 [(625,p 0x32c98a48c520a94730939441c834618830c2),(208,p 0x32c98a48c520992730839439c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step70766 : Forces 13 101 10 [1,3,0,0,7,8,9,5,6,0,0,2] [] Required := by
  refine priced 33 [(3,p 0xcb26292314814a38f2c518828c2),(1,p 0x32b94a48b1c318818c2),(1,p 0x18b5891c318818c2)] ?_
  decide +kernel

theorem step70767 : Forces 13 101 10 [1,3,0,0,7,8,0,5,6,9,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step70768 : Forces 13 101 10 [1,3,0,0,7,8,0,5,6,0,9,2] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step32989 : Forces 13 101 9 [1,3,0,0,7,8,0,5,6,0,0,2] [] Required := by
  refine splitGap ?_ step70763 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70764⟩, step70765⟩, True.intro⟩, True.intro⟩, step70766⟩, True.intro⟩, True.intro⟩, step70767⟩, step70768⟩, True.intro⟩
  decide +kernel

theorem step32990 : Forces 13 101 9 [1,3,0,0,7,0,8,5,6,0,0,2] [] Required := by
  refine priced 9999 [(952,p 0x659314918a40a51c992628f2c518828c2),(477,p 0x19294a0c63091c318818c2)] ?_
  decide +kernel

theorem step32991 : Forces 13 101 9 [1,3,0,0,7,0,0,5,6,8,0,2] [] Required := by
  refine priced 9 [(1,p 0x64c5a862d231682a990628d2c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step70769 : Forces 13 101 10 [1,3,0,0,7,0,0,5,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x326292314826990628f2c518828c2),(1,p 0x1931492688e628d24418820c2),(1,p 0x314a2278c628b1c318818c2)] ?_
  decide +kernel

theorem step70770 : Forces 13 101 10 [1,3,9,0,7,0,0,5,6,0,8,2] [] Required := by
  refine priced 9997 [(238,p 0x19314918a4154c931468c41862083102),(476,p 0x19314918a4154c831468a41852082902),(238,p 0x19314918a4134c831468a41852082902),(715,p 0x52943c63182108),(714,p 0x1e318c)] ?_
  decide +kernel

theorem step293714 : Forces 13 101 13 [1,3,0,9,7,0,0,5,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a4134c831439882c518828c2),(1,p 0xc98a493447314318824418820c2),(1,p 0xc52889e318a1c318818c2)] ?_
  decide +kernel

theorem step293715 : Forces 13 101 13 [1,3,12,9,7,0,0,5,6,0,8,2] [] Required := by
  refine collision 0 3 3 5 16 ?_
  decide +kernel

theorem step372031 : Forces 13 101 14 [1,3,0,9,7,12,0,5,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step372032 : Forces 13 101 14 [1,3,13,9,7,12,0,5,6,0,8,2] [] Required := by
  refine collision 1 3 3 5 16 ?_
  decide +kernel

theorem step372033 : Forces 13 101 14 [1,3,0,9,7,12,13,5,6,0,8,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520528e34618830c2),(667,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step372034 : Forces 13 101 14 [1,3,0,9,7,12,0,5,6,13,8,2] [] Required := by
  refine collision 4 6 8 10 19 ?_
  decide +kernel

theorem step293716 : Forces 13 101 13 [1,3,0,9,7,12,0,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step372031 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372032⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372033⟩, True.intro⟩, True.intro⟩, step372034⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372035 : Forces 13 101 14 [1,3,0,9,7,0,12,5,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c52462904c831439882c518828c2),(1,p 0x326292447314318824418820c2),(1,p 0x314a1e318a1c318818c2)] ?_
  decide +kernel

theorem step372036 : Forces 13 101 14 [1,3,13,9,7,0,12,5,6,0,8,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step372037 : Forces 13 101 14 [1,3,0,9,7,13,12,5,6,0,8,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520528e34618830c2),(667,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step372038 : Forces 13 101 14 [1,3,0,9,7,0,12,5,6,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step293717 : Forces 13 101 13 [1,3,0,9,7,0,12,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step372035 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372036⟩, True.intro⟩, True.intro⟩, step372037⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372038⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293718 : Forces 13 101 13 [1,3,0,9,7,0,0,5,6,12,8,2] [] Required := by
  refine priced 9 [(1,p 0x154c731431882c518828c2)] ?_
  decide +kernel

theorem step202990 : Forces 13 101 12 [1,3,0,9,7,0,0,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step293714 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293715⟩, True.intro⟩, True.intro⟩, step293716⟩, step293717⟩, True.intro⟩, True.intro⟩, step293718⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128523 : Forces 13 101 11 [1,3,0,9,7,0,0,5,6,0,8,2] [] Required := by
  refine advance 7 9 ?_ step202990
  decide +kernel

theorem step70771 : Forces 13 101 10 [1,3,0,9,7,0,0,5,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128523
  decide +kernel

theorem step293719 : Forces 13 101 13 [1,3,0,0,7,9,0,5,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step293720 : Forces 13 101 13 [1,3,12,0,7,9,0,5,6,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step372039 : Forces 13 101 14 [1,3,0,12,7,9,0,5,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step372040 : Forces 13 101 14 [1,3,13,12,7,9,0,5,6,0,8,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step372041 : Forces 13 101 14 [1,3,0,12,7,9,13,5,6,0,8,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520528e34618830c2),(667,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step372042 : Forces 13 101 14 [1,3,0,12,7,9,0,5,6,13,8,2] [] Required := by
  refine collision 3 5 8 10 19 ?_
  decide +kernel

theorem step293721 : Forces 13 101 13 [1,3,0,12,7,9,0,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step372039 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372040⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372041⟩, True.intro⟩, True.intro⟩, step372042⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372043 : Forces 13 101 14 [1,3,0,0,7,9,12,5,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step372044 : Forces 13 101 14 [1,3,13,0,7,9,12,5,6,0,8,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step372045 : Forces 13 101 14 [1,3,0,13,7,9,12,5,6,0,8,2] [] Required := by
  refine priced 10000 [(333,p 0xc98a48c520528e34618830c2),(667,p 0xc98a48c520528e2c518828c2)] ?_
  decide +kernel

theorem step372046 : Forces 13 101 14 [1,3,0,0,7,9,12,5,6,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step293722 : Forces 13 101 13 [1,3,0,0,7,9,12,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step372043 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372044⟩, step372045⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372046⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293723 : Forces 13 101 13 [1,3,0,0,7,9,0,5,6,12,8,2] [] Required := by
  refine priced 9 [(1,p 0x1524e610728d2c518828c2)] ?_
  decide +kernel

theorem step202991 : Forces 13 101 12 [1,3,0,0,7,9,0,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step293719 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293720⟩, step293721⟩, True.intro⟩, True.intro⟩, step293722⟩, True.intro⟩, True.intro⟩, step293723⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128524 : Forces 13 101 11 [1,3,0,0,7,9,0,5,6,0,8,2] [] Required := by
  refine advance 7 9 ?_ step202991
  decide +kernel

theorem step70772 : Forces 13 101 10 [1,3,0,0,7,9,0,5,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128524
  decide +kernel

theorem step70773 : Forces 13 101 10 [1,3,0,0,7,0,9,5,6,0,8,2] [] Required := by
  refine priced 10000 [(667,p 0x19314918a40a51c992628f2c518828c2),(333,p 0x19314918a40a51c992628d2c518828c2),(333,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step70774 : Forces 13 101 10 [1,3,0,0,7,0,0,5,6,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x26990628f2c518828c2),(1,p 0x2688e628d24418820c2),(1,p 0x2278c628b1c318818c2)] ?_
  decide +kernel

theorem step32992 : Forces 13 101 9 [1,3,0,0,7,0,0,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step70769 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70770⟩, step70771⟩, True.intro⟩, step70772⟩, step70773⟩, True.intro⟩, True.intro⟩, step70774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14614 : Forces 13 101 8 [1,3,0,0,7,0,0,5,6,0,0,2] [] Required := by
  refine splitGap ?_ step32986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32987⟩, step32988⟩, True.intro⟩, step32989⟩, step32990⟩, True.intro⟩, True.intro⟩, step32991⟩, step32992⟩, True.intro⟩
  decide +kernel

theorem step32993 : Forces 13 101 9 [1,3,0,0,0,7,0,5,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629231482649cc44f2c518828c2),(1,p 0x65931492641cc3cd24418820c2),(1,p 0x19314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step32994 : Forces 13 101 9 [1,3,8,0,0,7,0,5,6,0,0,2] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step70775 : Forces 13 101 10 [1,3,0,8,0,7,0,5,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step70776 : Forces 13 101 10 [1,3,9,8,0,7,0,5,6,0,0,2] [] Required := by
  refine priced 10003 [(278,p 0x32c98a48c520992731118a40c51862883142),(1111,p 0x659294914a41320e61a3148),(278,p 0x32a94a4911ce61a2948),(1389,p 0xc94a50739c294a)] ?_
  decide +kernel

theorem step70777 : Forces 13 101 10 [1,3,0,8,9,7,0,5,6,0,0,2] [] Required := by
  refine priced 9997 [(625,p 0x32c98a48c520a94730939441c834618830c2),(208,p 0x32c98a48c520992730839439c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step70778 : Forces 13 101 10 [1,3,0,8,0,7,9,5,6,0,0,2] [] Required := by
  refine priced 10003 [(469,p 0x32c98a48c520628e294626414834618830c2),(52,p 0x1964c524629029471e314824418820c2),(677,p 0xcb2529229481a314824418820c2)] ?_
  decide +kernel

theorem step70779 : Forces 13 101 10 [1,3,0,8,0,7,0,5,6,9,0,2] [] Required := by
  refine priced 40 [(1,p 0x3262d4316918b41528e622394834618830c2),(1,p 0x3262d4316918b41528e622394834518828c2),(3,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step70780 : Forces 13 101 10 [1,3,0,8,0,7,0,5,6,0,9,2] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step32995 : Forces 13 101 9 [1,3,0,8,0,7,0,5,6,0,0,2] [] Required := by
  refine splitGap ?_ step70775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70776⟩, True.intro⟩, step70777⟩, True.intro⟩, step70778⟩, True.intro⟩, True.intro⟩, step70779⟩, step70780⟩, True.intro⟩
  decide +kernel

theorem step70781 : Forces 13 101 10 [1,3,0,0,8,7,0,5,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e610728f2c518828c2),(1,p 0x32c98a49320e60e728d24418820c2),(1,p 0x64c52888e730b1c318818c2)] ?_
  decide +kernel

theorem step70782 : Forces 13 101 10 [1,3,9,0,8,7,0,5,6,0,0,2] [] Required := by
  refine priced 40 [(3,p 0x32c98a48c520a92730939478c41862083102),(1,p 0xc94a50739c2108),(6,p 0x64a52839ce),(1,p 0x325294)] ?_
  decide +kernel

theorem step70783 : Forces 13 101 10 [1,3,0,9,8,7,0,5,6,0,0,2] [] Required := by
  refine priced 9997 [(625,p 0x32c98a48c520a94730939441c834618830c2),(208,p 0x32c98a48c520992730839439c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step70784 : Forces 13 101 10 [1,3,0,0,8,7,9,5,6,0,0,2] [] Required := by
  refine priced 33 [(3,p 0xcb26292314814a38f2c518828c2),(1,p 0x32b94a48b1c318818c2),(1,p 0x18b5891c318818c2)] ?_
  decide +kernel

theorem step70785 : Forces 13 101 10 [1,3,0,0,8,7,0,5,6,9,0,2] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step70786 : Forces 13 101 10 [1,3,0,0,8,7,0,5,6,0,9,2] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step32996 : Forces 13 101 9 [1,3,0,0,8,7,0,5,6,0,0,2] [] Required := by
  refine splitGap ?_ step70781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70782⟩, step70783⟩, True.intro⟩, True.intro⟩, step70784⟩, True.intro⟩, True.intro⟩, step70785⟩, step70786⟩, True.intro⟩
  decide +kernel

theorem step32997 : Forces 13 101 9 [1,3,0,0,0,7,8,5,6,0,0,2] [] Required := by
  refine priced 6 [(1,p 0x1964b524529044d24418820c2)] ?_
  decide +kernel

theorem step32998 : Forces 13 101 9 [1,3,0,0,0,7,0,5,6,8,0,2] [] Required := by
  refine priced 16 [(1,p 0x64c5a862d231682a49cc44d34518828c2),(1,p 0x64c5a862d231682649cc3cd24418820c2)] ?_
  decide +kernel

theorem step70787 : Forces 13 101 10 [1,3,0,0,0,7,0,5,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step70788 : Forces 13 101 10 [1,3,9,0,0,7,0,5,6,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x52941ce7162108)] ?_
  decide +kernel

theorem step293724 : Forces 13 101 13 [1,3,0,9,0,7,0,5,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step372047 : Forces 13 101 14 [1,3,12,9,0,7,0,5,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step415584 : Forces 13 101 15 [1,3,12,9,13,7,0,5,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step415585 : Forces 13 101 15 [1,3,12,9,13,7,14,5,6,0,8,2] [] Required := by
  refine collision 0 4 6 9 25 ?_
  decide +kernel

theorem step415586 : Forces 13 101 15 [1,3,12,9,13,7,0,5,6,14,8,2] [] Required := by
  refine collision 1 4 9 12 24 ?_
  decide +kernel

theorem step372048 : Forces 13 101 14 [1,3,12,9,13,7,0,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step415584 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415585⟩, True.intro⟩, True.intro⟩, step415586⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372049 : Forces 13 101 14 [1,3,12,9,0,7,13,5,6,0,8,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step372050 : Forces 13 101 14 [1,3,12,9,0,7,0,5,6,13,8,2] [] Required := by
  refine collision 2 4 9 11 21 ?_
  decide +kernel

theorem step293725 : Forces 13 101 13 [1,3,12,9,0,7,0,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step372047 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372048⟩, True.intro⟩, step372049⟩, True.intro⟩, True.intro⟩, step372050⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372051 : Forces 13 101 14 [1,3,0,9,12,7,0,5,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step415587 : Forces 13 101 15 [1,3,13,9,12,7,0,5,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c8),(1,p 0x3262924c839839ca),(1,p 0x314a2239cc)] ?_
  decide +kernel

theorem step415588 : Forces 13 101 15 [1,3,13,9,12,7,14,5,6,0,8,2] [] Required := by
  refine collision 1 4 6 9 25 ?_
  decide +kernel

theorem step415589 : Forces 13 101 15 [1,3,13,9,12,7,0,5,6,14,8,2] [] Required := by
  refine collision 2 4 9 11 22 ?_
  decide +kernel

theorem step372052 : Forces 13 101 14 [1,3,13,9,12,7,0,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step415587 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415588⟩, True.intro⟩, True.intro⟩, step415589⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step415590 : Forces 13 101 15 [1,3,0,9,12,7,13,5,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415591 : Forces 13 101 15 [1,3,14,9,12,7,13,5,6,0,8,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step415592 : Forces 13 101 15 [1,3,0,9,12,7,13,5,6,14,8,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step372053 : Forces 13 101 14 [1,3,0,9,12,7,13,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step415590 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415591⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415592⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372054 : Forces 13 101 14 [1,3,0,9,12,7,0,5,6,13,8,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step293726 : Forces 13 101 13 [1,3,0,9,12,7,0,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step372051 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372052⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372053⟩, True.intro⟩, True.intro⟩, step372054⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372055 : Forces 13 101 14 [1,3,0,9,0,7,12,5,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step372056 : Forces 13 101 14 [1,3,13,9,0,7,12,5,6,0,8,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step415593 : Forces 13 101 15 [1,3,0,9,13,7,12,5,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415594 : Forces 13 101 15 [1,3,14,9,13,7,12,5,6,0,8,2] [] Required := by
  refine collision 2 4 6 9 23 ?_
  decide +kernel

theorem step415595 : Forces 13 101 15 [1,3,0,9,13,7,12,5,6,14,8,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step372057 : Forces 13 101 14 [1,3,0,9,13,7,12,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step415593 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415594⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415595⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372058 : Forces 13 101 14 [1,3,0,9,0,7,12,5,6,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step293727 : Forces 13 101 13 [1,3,0,9,0,7,12,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step372055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372056⟩, True.intro⟩, step372057⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372058⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293728 : Forces 13 101 13 [1,3,0,9,0,7,0,5,6,12,8,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step202992 : Forces 13 101 12 [1,3,0,9,0,7,0,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step293724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293725⟩, True.intro⟩, step293726⟩, True.intro⟩, step293727⟩, True.intro⟩, True.intro⟩, step293728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128525 : Forces 13 101 11 [1,3,0,9,0,7,0,5,6,0,8,2] [] Required := by
  refine advance 7 9 ?_ step202992
  decide +kernel

theorem step70789 : Forces 13 101 10 [1,3,0,9,0,7,0,5,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128525
  decide +kernel

theorem step293729 : Forces 13 101 13 [1,3,0,0,9,7,0,5,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step293730 : Forces 13 101 13 [1,3,12,0,9,7,0,5,6,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step372059 : Forces 13 101 14 [1,3,0,12,9,7,0,5,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step372060 : Forces 13 101 14 [1,3,13,12,9,7,0,5,6,0,8,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step415596 : Forces 13 101 15 [1,3,0,12,9,7,13,5,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415597 : Forces 13 101 15 [1,3,14,12,9,7,13,5,6,0,8,2] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step415598 : Forces 13 101 15 [1,3,0,12,9,7,13,5,6,14,8,2] [] Required := by
  refine collision 6 9 9 12 24 ?_
  decide +kernel

theorem step372061 : Forces 13 101 14 [1,3,0,12,9,7,13,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step415596 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415597⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415598⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372062 : Forces 13 101 14 [1,3,0,12,9,7,0,5,6,13,8,2] [] Required := by
  refine collision 3 5 9 11 21 ?_
  decide +kernel

theorem step293731 : Forces 13 101 13 [1,3,0,12,9,7,0,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step372059 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372060⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372061⟩, True.intro⟩, True.intro⟩, step372062⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372063 : Forces 13 101 14 [1,3,0,0,9,7,12,5,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step372064 : Forces 13 101 14 [1,3,13,0,9,7,12,5,6,0,8,2] [] Required := by
  refine collision 0 3 6 8 17 ?_
  decide +kernel

theorem step415599 : Forces 13 101 15 [1,3,0,13,9,7,12,5,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x64c52462902c518828c2),(1,p 0x32629224418820c2),(1,p 0x62941c318818c2)] ?_
  decide +kernel

theorem step415600 : Forces 13 101 15 [1,3,14,13,9,7,12,5,6,0,8,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step415601 : Forces 13 101 15 [1,3,0,13,9,7,12,5,6,14,8,2] [] Required := by
  refine collision 5 8 9 12 24 ?_
  decide +kernel

theorem step372065 : Forces 13 101 14 [1,3,0,13,9,7,12,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step415599 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415600⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372066 : Forces 13 101 14 [1,3,0,0,9,7,12,5,6,13,8,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step293732 : Forces 13 101 13 [1,3,0,0,9,7,12,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step372063 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372064⟩, step372065⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372066⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372067 : Forces 13 101 14 [1,3,0,0,9,7,0,5,6,12,8,2] [13] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step372068 : Forces 13 101 14 [1,3,13,0,9,7,0,5,6,12,8,2] [] Required := by
  refine collision 1 3 4 6 16 ?_
  decide +kernel

theorem step372069 : Forces 13 101 14 [1,3,0,13,9,7,0,5,6,12,8,2] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step372070 : Forces 13 101 14 [1,3,0,0,9,7,13,5,6,12,8,2] [] Required := by
  refine collision 5 7 9 11 20 ?_
  decide +kernel

theorem step293733 : Forces 13 101 13 [1,3,0,0,9,7,0,5,6,12,8,2] [] Required := by
  refine splitGap ?_ step372067 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372068⟩, step372069⟩, True.intro⟩, True.intro⟩, step372070⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202993 : Forces 13 101 12 [1,3,0,0,9,7,0,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step293729 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293730⟩, step293731⟩, True.intro⟩, True.intro⟩, step293732⟩, True.intro⟩, True.intro⟩, step293733⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128526 : Forces 13 101 11 [1,3,0,0,9,7,0,5,6,0,8,2] [] Required := by
  refine advance 7 9 ?_ step202993
  decide +kernel

theorem step70790 : Forces 13 101 10 [1,3,0,0,9,7,0,5,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128526
  decide +kernel

theorem step293734 : Forces 13 101 13 [1,3,0,0,0,7,9,5,6,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step293735 : Forces 13 101 13 [1,3,12,0,0,7,9,5,6,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step372071 : Forces 13 101 14 [1,3,0,12,0,7,9,5,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step372072 : Forces 13 101 14 [1,3,13,12,0,7,9,5,6,0,8,2] [] Required := by
  refine collision 1 3 5 7 16 ?_
  decide +kernel

theorem step372073 : Forces 13 101 14 [1,3,0,12,13,7,9,5,6,0,8,2] [] Required := by
  refine collision 4 6 6 9 20 ?_
  decide +kernel

theorem step372074 : Forces 13 101 14 [1,3,0,12,0,7,9,5,6,13,8,2] [] Required := by
  refine collision 5 8 9 11 21 ?_
  decide +kernel

theorem step293736 : Forces 13 101 13 [1,3,0,12,0,7,9,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step372071 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372072⟩, True.intro⟩, step372073⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step293737 : Forces 13 101 13 [1,3,0,0,12,7,9,5,6,0,8,2] [] Required := by
  refine priced 5002 [(345,p 0x64c5246290314714a31134518828c2),(517,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step293738 : Forces 13 101 13 [1,3,0,0,0,7,9,5,6,12,8,2] [] Required := by
  refine collision 6 9 9 11 20 ?_
  decide +kernel

theorem step202994 : Forces 13 101 12 [1,3,0,0,0,7,9,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step293734 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step293735⟩, step293736⟩, step293737⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step293738⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128527 : Forces 13 101 11 [1,3,0,0,0,7,9,5,6,0,8,2] [] Required := by
  refine advance 7 9 ?_ step202994
  decide +kernel

theorem step70791 : Forces 13 101 10 [1,3,0,0,0,7,9,5,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128527
  decide +kernel

theorem step70792 : Forces 13 101 10 [1,3,0,0,0,7,0,5,6,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step32999 : Forces 13 101 9 [1,3,0,0,0,7,0,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step70787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70788⟩, step70789⟩, step70790⟩, True.intro⟩, step70791⟩, True.intro⟩, True.intro⟩, step70792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14615 : Forces 13 101 8 [1,3,0,0,0,7,0,5,6,0,0,2] [] Required := by
  refine splitGap ?_ step32993 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32994⟩, step32995⟩, step32996⟩, True.intro⟩, step32997⟩, True.intro⟩, True.intro⟩, step32998⟩, step32999⟩, True.intro⟩
  decide +kernel

theorem step33000 : Forces 13 101 9 [1,3,0,0,0,0,7,5,6,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0x659314918a41344f2c518828c2),(1,p 0x32c98a4913cd24418820c2),(1,p 0xc98a50f34b1c318818c2)] ?_
  decide +kernel

theorem step33001 : Forces 13 101 9 [1,3,8,0,0,0,7,5,6,0,0,2] [] Required := by
  refine collision 1 3 7 9 11 ?_
  decide +kernel

theorem step70793 : Forces 13 101 10 [1,3,0,8,0,0,7,5,6,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98a48c5209a239482c518828c2),(1,p 0x1964c52489e314824418820c2),(1,p 0x64c52879a29481c318818c2)] ?_
  decide +kernel

theorem step70794 : Forces 13 101 10 [1,3,9,8,0,0,7,5,6,0,0,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step70795 : Forces 13 101 10 [1,3,0,8,9,0,7,5,6,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x32c98a48c520528e4c831441882c518828c2)] ?_
  decide +kernel

theorem step70796 : Forces 13 101 10 [1,3,0,8,0,9,7,5,6,0,0,2] [] Required := by
  refine priced 10003 [(469,p 0x32c98a48c520628e294626414834618830c2),(52,p 0x1964c524629029471e314824418820c2),(677,p 0xcb2529229481a314824418820c2)] ?_
  decide +kernel

theorem step70797 : Forces 13 101 10 [1,3,0,8,0,0,7,5,6,9,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step70798 : Forces 13 101 10 [1,3,0,8,0,0,7,5,6,0,9,2] [] Required := by
  refine collision 7 9 10 12 11 ?_
  decide +kernel

theorem step33002 : Forces 13 101 9 [1,3,0,8,0,0,7,5,6,0,0,2] [] Required := by
  refine splitGap ?_ step70793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70794⟩, True.intro⟩, step70795⟩, step70796⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70797⟩, step70798⟩, True.intro⟩
  decide +kernel

theorem step33003 : Forces 13 101 9 [1,3,0,0,8,0,7,5,6,0,0,2] [] Required := by
  refine priced 9999 [(952,p 0x659314918a40a51c992628f2c518828c2),(477,p 0x19294a0c63091c318818c2)] ?_
  decide +kernel

theorem step33004 : Forces 13 101 9 [1,3,0,0,0,8,7,5,6,0,0,2] [] Required := by
  refine priced 6 [(1,p 0x1964b524529044d24418820c2)] ?_
  decide +kernel

theorem step33005 : Forces 13 101 9 [1,3,0,0,0,0,7,5,6,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step70799 : Forces 13 101 10 [1,3,0,0,0,0,7,5,6,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x19314918a41344f2c518828c2),(1,p 0xc98a4913cd24418820c2),(1,p 0x18a50f34b1c318818c2)] ?_
  decide +kernel

theorem step70800 : Forces 13 101 10 [1,3,9,0,0,0,7,5,6,0,8,2] [] Required := by
  refine collision 1 3 6 8 12 ?_
  decide +kernel

theorem step372075 : Forces 13 101 14 [1,3,0,9,0,0,7,5,6,0,8,2] [13] Required := by
  refine priced 18 [(1,p 0xc98a48c5209a239482c518828c2),(1,p 0x64c52489e314824418820c2),(1,p 0xc52879a29481c318818c2)] ?_
  decide +kernel

theorem step372076 : Forces 13 101 14 [1,3,13,9,0,0,7,5,6,0,8,2] [] Required := by
  refine priced 1 [(1,p 0x294a1a294a)] ?_
  decide +kernel

theorem step372077 : Forces 13 101 14 [1,3,0,9,13,0,7,5,6,0,8,2] [] Required := by
  refine priced 11 [(1,p 0xc98a48c5205a8e4c831439882c518828c2),(2,p 0x631818c6)] ?_
  decide +kernel

theorem step415602 : Forces 13 101 15 [1,3,0,9,0,13,7,5,6,0,8,2] [14] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step415603 : Forces 13 101 15 [1,3,14,9,0,13,7,5,6,0,8,2] [] Required := by
  refine collision 0 3 6 9 18 ?_
  decide +kernel

theorem step415604 : Forces 13 101 15 [1,3,0,9,14,13,7,5,6,0,8,2] [] Required := by
  refine priced 12 [(1,p 0xc98a48c520628e2c518828c2)] ?_
  decide +kernel

theorem step415605 : Forces 13 101 15 [1,3,0,9,0,13,7,5,6,14,8,2] [] Required := by
  refine collision 5 7 8 10 20 ?_
  decide +kernel

theorem step372078 : Forces 13 101 14 [1,3,0,9,0,13,7,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step415602 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step415603⟩, True.intro⟩, step415604⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step415605⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step372079 : Forces 13 101 14 [1,3,0,9,0,0,7,5,6,13,8,2] [] Required := by
  refine priced 18 [(1,p 0x9a239482c518828c2),(1,p 0x89e314824418820c2),(1,p 0x79a29481c318818c2)] ?_
  decide +kernel

theorem step293739 : Forces 13 101 13 [1,3,0,9,0,0,7,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step372075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step372076⟩, True.intro⟩, step372077⟩, step372078⟩, True.intro⟩, True.intro⟩, True.intro⟩, step372079⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step202995 : Forces 13 101 12 [1,3,0,9,0,0,7,5,6,0,8,2] [] Required := by
  refine advance 6 8 ?_ step293739
  decide +kernel

theorem step128528 : Forces 13 101 11 [1,3,0,9,0,0,7,5,6,0,8,2] [] Required := by
  refine advance 7 9 ?_ step202995
  decide +kernel

theorem step70801 : Forces 13 101 10 [1,3,0,9,0,0,7,5,6,0,8,2] [] Required := by
  refine advance 10 12 ?_ step128528
  decide +kernel

theorem step70802 : Forces 13 101 10 [1,3,0,0,9,0,7,5,6,0,8,2] [] Required := by
  refine priced 10000 [(667,p 0x19314918a40a51c992628f2c518828c2),(333,p 0x19314918a40a51c992628d2c518828c2),(333,p 0xc63091c318818c2)] ?_
  decide +kernel

theorem step70803 : Forces 13 101 10 [1,3,0,0,0,9,7,5,6,0,8,2] [] Required := by
  refine priced 8 [(1,p 0xc98a48a520528e44d24418820c2),(2,p 0x59218c6)] ?_
  decide +kernel

theorem step70804 : Forces 13 101 10 [1,3,0,0,0,0,7,5,6,9,8,2] [] Required := by
  refine priced 18 [(1,p 0x1344f2c518828c2),(1,p 0x113cd24418820c2),(1,p 0xf34b1c318818c2)] ?_
  decide +kernel

theorem step33006 : Forces 13 101 9 [1,3,0,0,0,0,7,5,6,0,8,2] [] Required := by
  refine splitGap ?_ step70799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step70800⟩, step70801⟩, step70802⟩, step70803⟩, True.intro⟩, True.intro⟩, True.intro⟩, step70804⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14616 : Forces 13 101 8 [1,3,0,0,0,0,7,5,6,0,0,2] [] Required := by
  refine splitGap ?_ step33000 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step33001⟩, step33002⟩, step33003⟩, step33004⟩, True.intro⟩, True.intro⟩, True.intro⟩, step33005⟩, step33006⟩, True.intro⟩
  decide +kernel

theorem step14617 : Forces 13 101 8 [1,3,0,0,0,0,0,5,6,7,0,2] [] Required := by
  refine priced 40 [(3,p 0xc98b50c5a462d055344d34518828c2),(1,p 0xc98b50c5a462d05533cd24418820c2),(1,p 0xc98b50c5a462d04d134d24318818c2)] ?_
  decide +kernel

end Pure13L101
