import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step32351 : Forces 13 101 9 [1,3,0,0,0,5,0,6,7,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2629231482649cc44f2c518828c2),(1,p 0x65931492641cc3cd24418820c2),(1,p 0x19314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step68980 : Forces 13 101 10 [1,3,8,0,0,5,0,6,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62278a41852082902),(1,p 0x32c98a49320e61e68841842082102),(1,p 0xc98a5111ce61a2908)] ?_
  decide +kernel

theorem step68981 : Forces 13 101 10 [1,3,8,9,0,5,0,6,7,0,0,2] [] Required := by
  refine priced 10003 [(278,p 0x32c98a48c520992731118a40c51862883142),(1111,p 0x659294914a41320e61a3148),(278,p 0x32a94a4911ce61a2948),(1389,p 0xc94a50739c294a)] ?_
  decide +kernel

theorem step68982 : Forces 13 101 10 [1,3,8,0,9,5,0,6,7,0,0,2] [] Required := by
  refine priced 40 [(3,p 0x32c98a48c520a92730939478c41862083102),(1,p 0xc94a50739c2108),(6,p 0x64a52839ce),(1,p 0x325294)] ?_
  decide +kernel

theorem step68983 : Forces 13 101 10 [1,3,8,0,0,5,9,6,7,0,0,2] [] Required := by
  refine priced 10001 [(714,p 0x1964c524529029472258841842082102),(1072,p 0x65729491e58841842082102),(1071,p 0x19294a1a2108)] ?_
  decide +kernel

theorem step68984 : Forces 13 101 10 [1,3,8,0,0,5,0,6,7,9,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41528e62268c41852082902),(1,p 0xc98b51120e61a48841842082102),(2,p 0x62d61ce71a2108)] ?_
  decide +kernel

theorem step68985 : Forces 13 101 10 [1,3,8,0,0,5,0,6,7,0,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step32352 : Forces 13 101 9 [1,3,8,0,0,5,0,6,7,0,0,2] [] Required := by
  refine splitGap ?_ step68980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step68981⟩, step68982⟩, True.intro⟩, step68983⟩, True.intro⟩, True.intro⟩, step68984⟩, step68985⟩, True.intro⟩
  decide +kernel

theorem step68986 : Forces 13 101 10 [1,3,0,8,0,5,0,6,7,0,0,2] [9] Required := by
  refine priced 18 [(1,p 0x659314918a41324e62239482c518828c2),(1,p 0x32c98a49320e61e314824418820c2),(1,p 0xc98a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step68987 : Forces 13 101 10 [1,3,9,8,0,5,0,6,7,0,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step68988 : Forces 13 101 10 [1,3,0,8,9,5,0,6,7,0,0,2] [] Required := by
  refine priced 9997 [(625,p 0x32c98a48c520a94730939441c834618830c2),(208,p 0x32c98a48c520992730839439c834618830c2),(1250,p 0x2e5294)] ?_
  decide +kernel

theorem step68989 : Forces 13 101 10 [1,3,0,8,0,5,9,6,7,0,0,2] [] Required := by
  refine priced 9996 [(333,p 0x32c98a48c5205a8e294626414834618830c2),(1000,p 0xcb25a9229481e314824418820c2)] ?_
  decide +kernel

theorem step68990 : Forces 13 101 10 [1,3,0,8,0,5,0,6,7,9,0,2] [] Required := by
  refine priced 10005 [(195,p 0x3262d4316918b41528e626414834618830c2),(98,p 0x3262d4316918b41524e622394834618830c2),(927,p 0x3262d4316918b41324e61e31482c418820c2),(243,p 0xb5ac294a)] ?_
  decide +kernel

theorem step125813 : Forces 13 101 11 [1,3,0,8,0,5,0,6,7,0,9,2] [10] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step125814 : Forces 13 101 11 [1,3,10,8,0,5,0,6,7,0,9,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step289882 : Forces 13 101 13 [1,3,0,8,10,5,0,6,7,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step289883 : Forces 13 101 13 [1,3,12,8,10,5,0,6,7,0,9,2] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step289884 : Forces 13 101 13 [1,3,0,8,10,5,12,6,7,0,9,2] [] Required := by
  refine collision 3 5 6 8 18 ?_
  decide +kernel

theorem step289885 : Forces 13 101 13 [1,3,0,8,10,5,0,6,7,12,9,2] [] Required := by
  refine collision 3 6 9 12 23 ?_
  decide +kernel

theorem step199753 : Forces 13 101 12 [1,3,0,8,10,5,0,6,7,0,9,2] [] Required := by
  refine splitGap ?_ step289882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289883⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289884⟩, True.intro⟩, True.intro⟩, step289885⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125815 : Forces 13 101 11 [1,3,0,8,10,5,0,6,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step199753
  decide +kernel

theorem step289886 : Forces 13 101 13 [1,3,0,8,0,5,10,6,7,0,9,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step289887 : Forces 13 101 13 [1,3,12,8,0,5,10,6,7,0,9,2] [] Required := by
  refine collision 1 4 6 9 23 ?_
  decide +kernel

theorem step289888 : Forces 13 101 13 [1,3,0,8,12,5,10,6,7,0,9,2] [] Required := by
  refine priced 12 [(1,p 0x19314918a40a51c528c34618830c2)] ?_
  decide +kernel

theorem step289889 : Forces 13 101 13 [1,3,0,8,0,5,10,6,7,12,9,2] [] Required := by
  refine collision 6 9 9 12 23 ?_
  decide +kernel

theorem step199754 : Forces 13 101 12 [1,3,0,8,0,5,10,6,7,0,9,2] [] Required := by
  refine splitGap ?_ step289886 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289887⟩, True.intro⟩, step289888⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289889⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125816 : Forces 13 101 11 [1,3,0,8,0,5,10,6,7,0,9,2] [] Required := by
  refine advance 10 12 ?_ step199754
  decide +kernel

theorem step125817 : Forces 13 101 11 [1,3,0,8,0,5,0,6,7,10,9,2] [] Required := by
  refine priced 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step68991 : Forces 13 101 10 [1,3,0,8,0,5,0,6,7,0,9,2] [] Required := by
  refine splitGap ?_ step125813 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125814⟩, True.intro⟩, step125815⟩, True.intro⟩, step125816⟩, True.intro⟩, True.intro⟩, step125817⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32353 : Forces 13 101 9 [1,3,0,8,0,5,0,6,7,0,0,2] [] Required := by
  refine splitGap ?_ step68986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68987⟩, True.intro⟩, step68988⟩, True.intro⟩, step68989⟩, True.intro⟩, True.intro⟩, step68990⟩, step68991⟩, True.intro⟩
  decide +kernel

theorem step32354 : Forces 13 101 9 [1,3,0,0,8,5,0,6,7,0,0,2] [] Required := by
  refine collision 4 6 7 9 13 ?_
  decide +kernel

theorem step32355 : Forces 13 101 9 [1,3,0,0,0,5,8,6,7,0,0,2] [] Required := by
  refine collision 5 7 7 9 13 ?_
  decide +kernel

theorem step68992 : Forces 13 101 10 [1,3,0,0,0,5,0,6,7,8,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step68993 : Forces 13 101 10 [1,3,9,0,0,5,0,6,7,8,0,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step68994 : Forces 13 101 10 [1,3,0,9,0,5,0,6,7,8,0,2] [] Required := by
  refine priced 10005 [(195,p 0x3262d4316918b41528e626414834618830c2),(98,p 0x3262d4316918b41524e622394834618830c2),(927,p 0x3262d4316918b41324e61e31482c418820c2),(243,p 0xb5ac294a)] ?_
  decide +kernel

theorem step125818 : Forces 13 101 11 [1,3,0,0,9,5,0,6,7,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step125819 : Forces 13 101 11 [1,3,10,0,9,5,0,6,7,8,0,2] [] Required := by
  refine collision 1 3 7 9 13 ?_
  decide +kernel

theorem step125820 : Forces 13 101 11 [1,3,0,10,9,5,0,6,7,8,0,2] [] Required := by
  refine priced 10 [(1,p 0x19316a18b48c5a0a92730839439c834518828c2)] ?_
  decide +kernel

theorem step125821 : Forces 13 101 11 [1,3,0,0,9,5,10,6,7,8,0,2] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step125822 : Forces 13 101 11 [1,3,0,0,9,5,0,6,7,8,10,2] [] Required := by
  refine priced 6 [(1,p 0x1320e60e728d24418820c2)] ?_
  decide +kernel

theorem step68995 : Forces 13 101 10 [1,3,0,0,9,5,0,6,7,8,0,2] [] Required := by
  refine splitGap ?_ step125818 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125819⟩, step125820⟩, True.intro⟩, True.intro⟩, step125821⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125822⟩, True.intro⟩
  decide +kernel

theorem step68996 : Forces 13 101 10 [1,3,0,0,0,5,9,6,7,8,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step68997 : Forces 13 101 10 [1,3,0,0,0,5,0,6,7,8,9,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step32356 : Forces 13 101 9 [1,3,0,0,0,5,0,6,7,8,0,2] [] Required := by
  refine splitGap ?_ step68992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68993⟩, step68994⟩, step68995⟩, True.intro⟩, step68996⟩, True.intro⟩, True.intro⟩, True.intro⟩, step68997⟩, True.intro⟩
  decide +kernel

theorem step68998 : Forces 13 101 10 [1,3,0,0,0,5,0,6,7,0,8,2] [9] Required := by
  refine priced 18 [(1,p 0x32629231482649cc44f2c518828c2),(1,p 0x1931492641cc3cd24418820c2),(1,p 0x314a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step68999 : Forces 13 101 10 [1,3,9,0,0,5,0,6,7,0,8,2] [] Required := by
  refine collision 0 3 7 9 13 ?_
  decide +kernel

theorem step199755 : Forces 13 101 12 [1,3,0,9,0,5,0,6,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step289890 : Forces 13 101 13 [1,3,11,9,0,5,0,6,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step289891 : Forces 13 101 13 [1,3,11,9,12,5,0,6,7,0,8,2] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step289892 : Forces 13 101 13 [1,3,11,9,0,5,12,6,7,0,8,2] [] Required := by
  refine collision 1 4 5 8 23 ?_
  decide +kernel

theorem step289893 : Forces 13 101 13 [1,3,11,9,0,5,0,6,7,12,8,2] [] Required := by
  refine collision 2 4 9 11 20 ?_
  decide +kernel

theorem step199756 : Forces 13 101 12 [1,3,11,9,0,5,0,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step289890 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289891⟩, True.intro⟩, step289892⟩, True.intro⟩, True.intro⟩, step289893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289894 : Forces 13 101 13 [1,3,0,9,11,5,0,6,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step289895 : Forces 13 101 13 [1,3,12,9,11,5,0,6,7,0,8,2] [] Required := by
  refine collision 0 3 4 6 16 ?_
  decide +kernel

theorem step289896 : Forces 13 101 13 [1,3,0,9,11,5,12,6,7,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step289897 : Forces 13 101 13 [1,3,0,9,11,5,0,6,7,12,8,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step199757 : Forces 13 101 12 [1,3,0,9,11,5,0,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step289894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289895⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289896⟩, True.intro⟩, True.intro⟩, step289897⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289898 : Forces 13 101 13 [1,3,0,9,0,5,11,6,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step289899 : Forces 13 101 13 [1,3,12,9,0,5,11,6,7,0,8,2] [] Required := by
  refine collision 1 4 6 9 24 ?_
  decide +kernel

theorem step289900 : Forces 13 101 13 [1,3,0,9,12,5,11,6,7,0,8,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step289901 : Forces 13 101 13 [1,3,0,9,0,5,11,6,7,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step199758 : Forces 13 101 12 [1,3,0,9,0,5,11,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step289898 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289899⟩, True.intro⟩, step289900⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289901⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289902 : Forces 13 101 13 [1,3,0,9,0,5,0,6,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step289903 : Forces 13 101 13 [1,3,12,9,0,5,0,6,7,11,8,2] [] Required := by
  refine collision 2 4 9 12 21 ?_
  decide +kernel

theorem step289904 : Forces 13 101 13 [1,3,0,9,12,5,0,6,7,11,8,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step289905 : Forces 13 101 13 [1,3,0,9,0,5,12,6,7,11,8,2] [] Required := by
  refine collision 6 8 8 10 18 ?_
  decide +kernel

theorem step199759 : Forces 13 101 12 [1,3,0,9,0,5,0,6,7,11,8,2] [] Required := by
  refine splitGap ?_ step289902 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289903⟩, True.intro⟩, step289904⟩, True.intro⟩, step289905⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125823 : Forces 13 101 11 [1,3,0,9,0,5,0,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step199755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199756⟩, True.intro⟩, step199757⟩, True.intro⟩, step199758⟩, True.intro⟩, True.intro⟩, step199759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69000 : Forces 13 101 10 [1,3,0,9,0,5,0,6,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125823
  decide +kernel

theorem step199760 : Forces 13 101 12 [1,3,0,0,9,5,0,6,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e610728f2c518828c2),(1,p 0xc98a49320e60e728d24418820c2),(1,p 0xc52888e730b1c318818c2)] ?_
  decide +kernel

theorem step199761 : Forces 13 101 12 [1,3,11,0,9,5,0,6,7,0,8,2] [] Required := by
  refine collision 1 3 4 6 14 ?_
  decide +kernel

theorem step289906 : Forces 13 101 13 [1,3,0,11,9,5,0,6,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c520992730839439c82c518828c2),(1,p 0x3262924c839839ca24418820c2),(1,p 0x314a2239cc1c318818c2)] ?_
  decide +kernel

theorem step289907 : Forces 13 101 13 [1,3,12,11,9,5,0,6,7,0,8,2] [] Required := by
  refine priced 10002 [(213,p 0xc98a48c520b92730939441c8),(638,p 0xc98a48c520992730839439c8),(213,p 0x64c52462904c939839ca)] ?_
  decide +kernel

theorem step289908 : Forces 13 101 13 [1,3,0,11,9,5,12,6,7,0,8,2] [] Required := by
  refine collision 3 6 6 9 25 ?_
  decide +kernel

theorem step289909 : Forces 13 101 13 [1,3,0,11,9,5,0,6,7,12,8,2] [] Required := by
  refine collision 3 5 9 11 20 ?_
  decide +kernel

theorem step199762 : Forces 13 101 12 [1,3,0,11,9,5,0,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step289906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289907⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289908⟩, True.intro⟩, True.intro⟩, step289909⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289910 : Forces 13 101 13 [1,3,0,0,9,5,11,6,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step289911 : Forces 13 101 13 [1,3,12,0,9,5,11,6,7,0,8,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step289912 : Forces 13 101 13 [1,3,0,12,9,5,11,6,7,0,8,2] [] Required := by
  refine priced 23 [(1,p 0x19314918a40c51c5a8c3c618830c2),(1,p 0x64c524629034518828c2)] ?_
  decide +kernel

theorem step289913 : Forces 13 101 13 [1,3,0,0,9,5,11,6,7,12,8,2] [] Required := by
  refine collision 5 8 9 12 22 ?_
  decide +kernel

theorem step199763 : Forces 13 101 12 [1,3,0,0,9,5,11,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step289910 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289911⟩, step289912⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289913⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289914 : Forces 13 101 13 [1,3,0,0,9,5,0,6,7,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step289915 : Forces 13 101 13 [1,3,12,0,9,5,0,6,7,11,8,2] [] Required := by
  refine priced 1 [(1,p 0x739c2108)] ?_
  decide +kernel

theorem step289916 : Forces 13 101 13 [1,3,0,12,9,5,0,6,7,11,8,2] [] Required := by
  refine collision 3 5 9 12 21 ?_
  decide +kernel

theorem step289917 : Forces 13 101 13 [1,3,0,0,9,5,12,6,7,11,8,2] [] Required := by
  refine collision 4 7 8 11 26 ?_
  decide +kernel

theorem step199764 : Forces 13 101 12 [1,3,0,0,9,5,0,6,7,11,8,2] [] Required := by
  refine splitGap ?_ step289914 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289915⟩, step289916⟩, True.intro⟩, True.intro⟩, step289917⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125824 : Forces 13 101 11 [1,3,0,0,9,5,0,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step199760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199761⟩, step199762⟩, True.intro⟩, True.intro⟩, step199763⟩, True.intro⟩, True.intro⟩, step199764⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69001 : Forces 13 101 10 [1,3,0,0,9,5,0,6,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125824
  decide +kernel

theorem step199765 : Forces 13 101 12 [1,3,0,0,0,5,9,6,7,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x64c524629044f2c518828c2),(1,p 0x3262923cd24418820c2),(1,p 0x629434b1c318818c2)] ?_
  decide +kernel

theorem step199766 : Forces 13 101 12 [1,3,11,0,0,5,9,6,7,0,8,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step289918 : Forces 13 101 13 [1,3,0,11,0,5,9,6,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x32629231482239482c518828c2),(1,p 0x1931491e314824418820c2),(1,p 0x314a1a29481c318818c2)] ?_
  decide +kernel

theorem step289919 : Forces 13 101 13 [1,3,12,11,0,5,9,6,7,0,8,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step289920 : Forces 13 101 13 [1,3,0,11,12,5,9,6,7,0,8,2] [] Required := by
  refine priced 9998 [(513,p 0x19314918a40c51c5a8c3c618830c2),(256,p 0xc98a48c5205a8e3c618830c2)] ?_
  decide +kernel

theorem step289921 : Forces 13 101 13 [1,3,0,11,0,5,9,6,7,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step199767 : Forces 13 101 12 [1,3,0,11,0,5,9,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step289918 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289919⟩, True.intro⟩, step289920⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289921⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step289922 : Forces 13 101 13 [1,3,0,0,11,5,9,6,7,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step289923 : Forces 13 101 13 [1,3,12,0,11,5,9,6,7,0,8,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step289924 : Forces 13 101 13 [1,3,0,12,11,5,9,6,7,0,8,2] [] Required := by
  refine priced 10005 [(435,p 0x19314918a40c51c628c3c618830c2),(435,p 0x64c5245a9024418820c2),(1739,p 0x18c6)] ?_
  decide +kernel

theorem step289925 : Forces 13 101 13 [1,3,0,0,11,5,9,6,7,12,8,2] [] Required := by
  refine collision 6 9 9 12 22 ?_
  decide +kernel

theorem step199768 : Forces 13 101 12 [1,3,0,0,11,5,9,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step289922 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289923⟩, step289924⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289925⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199769 : Forces 13 101 12 [1,3,0,0,0,5,9,6,7,11,8,2] [] Required := by
  refine priced 18 [(1,p 0x44f2c518828c2),(1,p 0x3cd24418820c2),(1,p 0x34b1c318818c2)] ?_
  decide +kernel

theorem step125825 : Forces 13 101 11 [1,3,0,0,0,5,9,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step199765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199766⟩, step199767⟩, step199768⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69002 : Forces 13 101 10 [1,3,0,0,0,5,9,6,7,0,8,2] [] Required := by
  refine advance 10 12 ?_ step125825
  decide +kernel

theorem step69003 : Forces 13 101 10 [1,3,0,0,0,5,0,6,7,9,8,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step32357 : Forces 13 101 9 [1,3,0,0,0,5,0,6,7,0,8,2] [] Required := by
  refine splitGap ?_ step68998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step68999⟩, step69000⟩, step69001⟩, True.intro⟩, step69002⟩, True.intro⟩, True.intro⟩, step69003⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14480 : Forces 13 101 8 [1,3,0,0,0,5,0,6,7,0,0,2] [] Required := by
  refine splitGap ?_ step32351 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32352⟩, step32353⟩, step32354⟩, True.intro⟩, step32355⟩, True.intro⟩, True.intro⟩, step32356⟩, step32357⟩, True.intro⟩
  decide +kernel

theorem step32358 : Forces 13 101 9 [1,3,0,0,0,5,0,6,0,7,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step69004 : Forces 13 101 10 [1,3,8,0,0,5,0,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62278a41852082902),(1,p 0x64c5a8c92941320e61e68841842082102),(1,p 0x64c5a899294111ce61a2908)] ?_
  decide +kernel

theorem step69005 : Forces 13 101 10 [1,3,8,9,0,5,0,6,0,7,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a94731120a40c51862883142),(294,p 0xc98b51929282641cc3462902946),(294,p 0x64c5a8a94941320e61a2948),(294,p 0x64c5a8a9494111ce61a2948),(883,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step125826 : Forces 13 101 11 [1,3,8,0,9,5,0,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839478a41852082902),(1,p 0x3262d46494a0990730739468841842082102),(1,p 0x19316a264a504473982908)] ?_
  decide +kernel

theorem step125827 : Forces 13 101 11 [1,3,8,10,9,5,0,6,0,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c8),(1,p 0x19316a324a504c839839ca),(1,p 0xc98b51325282239cc)] ?_
  decide +kernel

theorem step125828 : Forces 13 101 11 [1,3,8,0,9,5,10,6,0,7,0,2] [] Required := by
  refine priced 10006 [(455,p 0x19316a326250292714930949488e41862083102),(909,p 0x3262d45494a02908),(1363,p 0x18b5894a42108)] ?_
  decide +kernel

theorem step125829 : Forces 13 101 11 [1,3,8,0,9,5,0,6,10,7,0,2] [] Required := by
  refine priced 9998 [(323,p 0x19316a18b48c5a0a94730939478c41862083102),(483,p 0x19316a18b48c5a0a92730839468c41862083102),(1775,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step125830 : Forces 13 101 11 [1,3,8,0,9,5,0,6,0,7,10,2] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step69006 : Forces 13 101 10 [1,3,8,0,9,5,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step125826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step125827⟩, True.intro⟩, True.intro⟩, step125828⟩, True.intro⟩, step125829⟩, True.intro⟩, step125830⟩, True.intro⟩
  decide +kernel

theorem step69007 : Forces 13 101 10 [1,3,8,0,0,5,9,6,0,7,0,2] [] Required := by
  refine priced 10001 [(1667,p 0x19316a2a525025271e58841842082102),(1666,p 0x62d625291a2108)] ?_
  decide +kernel

theorem step69008 : Forces 13 101 10 [1,3,8,0,0,5,0,6,9,7,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step69009 : Forces 13 101 10 [1,3,8,0,0,5,0,6,0,7,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step32359 : Forces 13 101 9 [1,3,8,0,0,5,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step69004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step69005⟩, step69006⟩, True.intro⟩, step69007⟩, True.intro⟩, step69008⟩, True.intro⟩, step69009⟩, True.intro⟩
  decide +kernel

theorem step69010 : Forces 13 101 10 [1,3,0,8,0,5,0,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step69011 : Forces 13 101 10 [1,3,9,8,0,5,0,6,0,7,0,2] [] Required := by
  refine priced 10000 [(294,p 0x3262d464c4a0a94731120a40c51862883142),(294,p 0xc98b51929282641cc3462902946),(294,p 0x64c5a8a94941320e61a2948),(294,p 0x64c5a8a9494111ce61a2948),(883,p 0x64c5a899294111ce61a2948)] ?_
  decide +kernel

theorem step125831 : Forces 13 101 11 [1,3,0,8,9,5,0,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step125832 : Forces 13 101 11 [1,3,10,8,9,5,0,6,0,7,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step125833 : Forces 13 101 11 [1,3,0,8,9,5,10,6,0,7,0,2] [] Required := by
  refine priced 25 [(1,p 0xc98b519312814938a4984a4a3c618830c2),(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step125834 : Forces 13 101 11 [1,3,0,8,9,5,0,6,10,7,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step125835 : Forces 13 101 11 [1,3,0,8,9,5,0,6,0,7,10,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step69012 : Forces 13 101 10 [1,3,0,8,9,5,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step125831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125832⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125833⟩, True.intro⟩, step125834⟩, True.intro⟩, step125835⟩, True.intro⟩
  decide +kernel

theorem step125836 : Forces 13 101 11 [1,3,0,8,0,5,9,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step125837 : Forces 13 101 11 [1,3,10,8,0,5,9,6,0,7,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step125838 : Forces 13 101 11 [1,3,0,8,10,5,9,6,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step125839 : Forces 13 101 11 [1,3,0,8,0,5,9,6,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step199770 : Forces 13 101 12 [1,3,0,8,0,5,9,6,0,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step199771 : Forces 13 101 12 [1,3,11,8,0,5,9,6,0,7,10,2] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step199772 : Forces 13 101 12 [1,3,0,8,11,5,9,6,0,7,10,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step199773 : Forces 13 101 12 [1,3,0,8,0,5,9,6,11,7,10,2] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step125840 : Forces 13 101 11 [1,3,0,8,0,5,9,6,0,7,10,2] [] Required := by
  refine splitGap ?_ step199770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199771⟩, True.intro⟩, step199772⟩, True.intro⟩, True.intro⟩, True.intro⟩, step199773⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69013 : Forces 13 101 10 [1,3,0,8,0,5,9,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step125836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125837⟩, True.intro⟩, step125838⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125839⟩, True.intro⟩, step125840⟩, True.intro⟩
  decide +kernel

theorem step125841 : Forces 13 101 11 [1,3,0,8,0,5,0,6,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step125842 : Forces 13 101 11 [1,3,10,8,0,5,0,6,9,7,0,2] [] Required := by
  refine collision 0 4 7 10 22 ?_
  decide +kernel

theorem step125843 : Forces 13 101 11 [1,3,0,8,10,5,0,6,9,7,0,2] [] Required := by
  refine collision 4 6 7 9 15 ?_
  decide +kernel

theorem step125844 : Forces 13 101 11 [1,3,0,8,0,5,10,6,9,7,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step125845 : Forces 13 101 11 [1,3,0,8,0,5,0,6,9,7,10,2] [] Required := by
  refine priced 6 [(1,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step69014 : Forces 13 101 10 [1,3,0,8,0,5,0,6,9,7,0,2] [] Required := by
  refine splitGap ?_ step125841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125842⟩, True.intro⟩, step125843⟩, True.intro⟩, step125844⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125845⟩, True.intro⟩
  decide +kernel

theorem step125846 : Forces 13 101 11 [1,3,0,8,0,5,0,6,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step125847 : Forces 13 101 11 [1,3,10,8,0,5,0,6,0,7,9,2] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step125848 : Forces 13 101 11 [1,3,0,8,10,5,0,6,0,7,9,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step125849 : Forces 13 101 11 [1,3,0,8,0,5,10,6,0,7,9,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step125850 : Forces 13 101 11 [1,3,0,8,0,5,0,6,10,7,9,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step69015 : Forces 13 101 10 [1,3,0,8,0,5,0,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step125846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125847⟩, True.intro⟩, step125848⟩, True.intro⟩, step125849⟩, True.intro⟩, step125850⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32360 : Forces 13 101 9 [1,3,0,8,0,5,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step69010 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69011⟩, True.intro⟩, step69012⟩, True.intro⟩, step69013⟩, True.intro⟩, step69014⟩, True.intro⟩, step69015⟩, True.intro⟩
  decide +kernel

theorem step69016 : Forces 13 101 10 [1,3,0,0,8,5,0,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step69017 : Forces 13 101 10 [1,3,9,0,8,5,0,6,0,7,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step125851 : Forces 13 101 11 [1,3,0,9,8,5,0,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a0992730839439c82c518828c2),(1,p 0x19316a324a504c839839ca24418820c2),(1,p 0xc98b51325282239cc1c318818c2)] ?_
  decide +kernel

theorem step125852 : Forces 13 101 11 [1,3,10,9,8,5,0,6,0,7,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step125853 : Forces 13 101 11 [1,3,0,9,8,5,10,6,0,7,0,2] [] Required := by
  refine priced 25 [(1,p 0xc98b519312814938a4984a4a3c618830c2),(1,p 0x64c5a8c98940a49c524c34618830c2)] ?_
  decide +kernel

theorem step125854 : Forces 13 101 11 [1,3,0,9,8,5,0,6,10,7,0,2] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step125855 : Forces 13 101 11 [1,3,0,9,8,5,0,6,0,7,10,2] [] Required := by
  refine collision 3 5 9 11 17 ?_
  decide +kernel

theorem step69018 : Forces 13 101 10 [1,3,0,9,8,5,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step125851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125852⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125853⟩, True.intro⟩, step125854⟩, True.intro⟩, step125855⟩, True.intro⟩
  decide +kernel

theorem step69019 : Forces 13 101 10 [1,3,0,0,8,5,9,6,0,7,0,2] [] Required := by
  refine priced 10000 [(357,p 0x3262d464c4a0524e29261292913c618830c2),(1072,p 0x64c5a8a92940d1c318818c2),(714,p 0x64c5a8a92940b1c318818c2)] ?_
  decide +kernel

theorem step125856 : Forces 13 101 11 [1,3,0,0,8,5,0,6,9,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step125857 : Forces 13 101 11 [1,3,10,0,8,5,0,6,9,7,0,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step125858 : Forces 13 101 11 [1,3,0,10,8,5,0,6,9,7,0,2] [] Required := by
  refine priced 9997 [(625,p 0x19316a18b48c5a0a94730939441c834618830c2),(208,p 0x19316a18b48c5a0992730839439c834618830c2)] ?_
  decide +kernel

theorem step125859 : Forces 13 101 11 [1,3,0,0,8,5,10,6,9,7,0,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step199774 : Forces 13 101 12 [1,3,0,0,8,5,0,6,9,7,10,2] [11] Required := by
  refine priced 18 [(1,p 0x1324e610728f2c518828c2),(1,p 0x1320e60e728d24418820c2),(1,p 0x88e730b1c318818c2)] ?_
  decide +kernel

theorem step199775 : Forces 13 101 12 [1,3,11,0,8,5,0,6,9,7,10,2] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step199776 : Forces 13 101 12 [1,3,0,11,8,5,0,6,9,7,10,2] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step199777 : Forces 13 101 12 [1,3,0,0,8,5,11,6,9,7,10,2] [] Required := by
  refine collision 6 8 9 11 17 ?_
  decide +kernel

theorem step125860 : Forces 13 101 11 [1,3,0,0,8,5,0,6,9,7,10,2] [] Required := by
  refine splitGap ?_ step199774 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199775⟩, step199776⟩, True.intro⟩, True.intro⟩, step199777⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69020 : Forces 13 101 10 [1,3,0,0,8,5,0,6,9,7,0,2] [] Required := by
  refine splitGap ?_ step125856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125857⟩, step125858⟩, True.intro⟩, True.intro⟩, step125859⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125860⟩, True.intro⟩
  decide +kernel

theorem step125861 : Forces 13 101 11 [1,3,0,0,8,5,0,6,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step125862 : Forces 13 101 11 [1,3,10,0,8,5,0,6,0,7,9,2] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step125863 : Forces 13 101 11 [1,3,0,10,8,5,0,6,0,7,9,2] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step125864 : Forces 13 101 11 [1,3,0,0,8,5,10,6,0,7,9,2] [] Required := by
  refine collision 6 8 9 11 16 ?_
  decide +kernel

theorem step125865 : Forces 13 101 11 [1,3,0,0,8,5,0,6,10,7,9,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step69021 : Forces 13 101 10 [1,3,0,0,8,5,0,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step125861 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125862⟩, step125863⟩, True.intro⟩, True.intro⟩, step125864⟩, True.intro⟩, step125865⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32361 : Forces 13 101 9 [1,3,0,0,8,5,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step69016 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69017⟩, step69018⟩, True.intro⟩, True.intro⟩, step69019⟩, True.intro⟩, step69020⟩, True.intro⟩, step69021⟩, True.intro⟩
  decide +kernel

theorem step69022 : Forces 13 101 10 [1,3,0,0,0,5,8,6,0,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step69023 : Forces 13 101 10 [1,3,9,0,0,5,8,6,0,7,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step125866 : Forces 13 101 11 [1,3,0,9,0,5,8,6,0,7,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step125867 : Forces 13 101 11 [1,3,10,9,0,5,8,6,0,7,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step125868 : Forces 13 101 11 [1,3,0,9,10,5,8,6,0,7,0,2] [] Required := by
  refine collision 3 5 5 8 19 ?_
  decide +kernel

theorem step125869 : Forces 13 101 11 [1,3,0,9,0,5,8,6,10,7,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step125870 : Forces 13 101 11 [1,3,0,9,0,5,8,6,0,7,10,2] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step69024 : Forces 13 101 10 [1,3,0,9,0,5,8,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step125866 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125867⟩, True.intro⟩, step125868⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125869⟩, True.intro⟩, step125870⟩, True.intro⟩
  decide +kernel

theorem step69025 : Forces 13 101 10 [1,3,0,0,9,5,8,6,0,7,0,2] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step69026 : Forces 13 101 10 [1,3,0,0,0,5,8,6,9,7,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step125871 : Forces 13 101 11 [1,3,0,0,0,5,8,6,0,7,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step125872 : Forces 13 101 11 [1,3,10,0,0,5,8,6,0,7,9,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step289926 : Forces 13 101 13 [1,3,0,10,0,5,8,6,0,7,9,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step289927 : Forces 13 101 13 [1,3,12,10,0,5,8,6,0,7,9,2] [] Required := by
  refine collision 0 3 9 11 16 ?_
  decide +kernel

theorem step436489 : Forces 13 101 16 [1,3,0,10,12,5,8,6,0,7,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step436490 : Forces 13 101 16 [1,3,15,10,12,5,8,6,0,7,9,2] [] Required := by
  refine collision 1 3 9 12 18 ?_
  decide +kernel

theorem step436491 : Forces 13 101 16 [1,3,0,10,12,5,8,6,15,7,9,2] [] Required := by
  refine collision 4 8 8 11 31 ?_
  decide +kernel

theorem step414350 : Forces 13 101 15 [1,3,0,10,12,5,8,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step436489 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step436490⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step436491⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step369415 : Forces 13 101 14 [1,3,0,10,12,5,8,6,0,7,9,2] [] Required := by
  refine advance 6 8 ?_ step414350
  decide +kernel

theorem step289928 : Forces 13 101 13 [1,3,0,10,12,5,8,6,0,7,9,2] [] Required := by
  refine advance 5 7 ?_ step369415
  decide +kernel

theorem step289929 : Forces 13 101 13 [1,3,0,10,0,5,8,6,12,7,9,2] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step199778 : Forces 13 101 12 [1,3,0,10,0,5,8,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step289926 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289927⟩, True.intro⟩, step289928⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289929⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step125873 : Forces 13 101 11 [1,3,0,10,0,5,8,6,0,7,9,2] [] Required := by
  refine advance 10 12 ?_ step199778
  decide +kernel

theorem step125874 : Forces 13 101 11 [1,3,0,0,10,5,8,6,0,7,9,2] [] Required := by
  refine priced 3 [(1,p 0xa92940d1c318818c2)] ?_
  decide +kernel

theorem step125875 : Forces 13 101 11 [1,3,0,0,0,5,8,6,10,7,9,2] [] Required := by
  refine collision 7 9 9 11 16 ?_
  decide +kernel

theorem step69027 : Forces 13 101 10 [1,3,0,0,0,5,8,6,0,7,9,2] [] Required := by
  refine splitGap ?_ step125871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step125872⟩, step125873⟩, step125874⟩, True.intro⟩, True.intro⟩, True.intro⟩, step125875⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step32362 : Forces 13 101 9 [1,3,0,0,0,5,8,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step69022 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69023⟩, step69024⟩, step69025⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69026⟩, True.intro⟩, step69027⟩, True.intro⟩
  decide +kernel

theorem step69028 : Forces 13 101 10 [1,3,0,0,0,5,0,6,8,7,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step69029 : Forces 13 101 10 [1,3,9,0,0,5,0,6,8,7,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41528e62268c41862083102),(2,p 0x3262d44473986922106)] ?_
  decide +kernel

theorem step69030 : Forces 13 101 10 [1,3,0,9,0,5,0,6,8,7,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d4316918b41524e622394834518828c2),(1,p 0x3262d4316918b41320e61e314824418820c2)] ?_
  decide +kernel

theorem step69031 : Forces 13 101 10 [1,3,0,0,9,5,0,6,8,7,0,2] [] Required := by
  refine collision 4 6 7 9 14 ?_
  decide +kernel

theorem step69032 : Forces 13 101 10 [1,3,0,0,0,5,9,6,8,7,0,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step69033 : Forces 13 101 10 [1,3,0,0,0,5,0,6,8,7,9,2] [] Required := by
  refine priced 6 [(1,p 0x2641cc3cd24418820c2)] ?_
  decide +kernel

theorem step32363 : Forces 13 101 9 [1,3,0,0,0,5,0,6,8,7,0,2] [] Required := by
  refine splitGap ?_ step69028 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69029⟩, step69030⟩, step69031⟩, True.intro⟩, step69032⟩, True.intro⟩, True.intro⟩, True.intro⟩, step69033⟩, True.intro⟩
  decide +kernel

theorem step69034 : Forces 13 101 10 [1,3,0,0,0,5,0,6,0,7,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step69035 : Forces 13 101 10 [1,3,9,0,0,5,0,6,0,7,8,2] [] Required := by
  refine priced 9 [(1,p 0xa94941120e61a58841842082102),(1,p 0x2a4a504473986922106),(2,p 0x4a521ce71a2108)] ?_
  decide +kernel

theorem step199779 : Forces 13 101 12 [1,3,0,9,0,5,0,6,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step199780 : Forces 13 101 12 [1,3,11,9,0,5,0,6,0,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step289930 : Forces 13 101 13 [1,3,0,9,11,5,0,6,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step289931 : Forces 13 101 13 [1,3,12,9,11,5,0,6,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step289932 : Forces 13 101 13 [1,3,0,9,11,5,12,6,0,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step289933 : Forces 13 101 13 [1,3,0,9,11,5,0,6,12,7,8,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step199781 : Forces 13 101 12 [1,3,0,9,11,5,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step289930 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289931⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289932⟩, True.intro⟩, step289933⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199782 : Forces 13 101 12 [1,3,0,9,0,5,11,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step199783 : Forces 13 101 12 [1,3,0,9,0,5,0,6,11,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step125876 : Forces 13 101 11 [1,3,0,9,0,5,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step199779 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199780⟩, True.intro⟩, step199781⟩, True.intro⟩, step199782⟩, True.intro⟩, step199783⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69036 : Forces 13 101 10 [1,3,0,9,0,5,0,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step125876
  decide +kernel

theorem step199784 : Forces 13 101 12 [1,3,0,0,9,5,0,6,0,7,8,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step199785 : Forces 13 101 12 [1,3,11,0,9,5,0,6,0,7,8,2] [] Required := by
  refine collision 0 3 9 11 15 ?_
  decide +kernel

theorem step289934 : Forces 13 101 13 [1,3,0,11,9,5,0,6,0,7,8,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step289935 : Forces 13 101 13 [1,3,12,11,9,5,0,6,0,7,8,2] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step289936 : Forces 13 101 13 [1,3,0,11,9,5,12,6,0,7,8,2] [] Required := by
  refine collision 5 7 9 12 17 ?_
  decide +kernel

theorem step289937 : Forces 13 101 13 [1,3,0,11,9,5,0,6,12,7,8,2] [] Required := by
  refine collision 3 6 7 10 25 ?_
  decide +kernel

theorem step199786 : Forces 13 101 12 [1,3,0,11,9,5,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step289934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step289935⟩, True.intro⟩, True.intro⟩, True.intro⟩, step289936⟩, True.intro⟩, step289937⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step199787 : Forces 13 101 12 [1,3,0,0,9,5,11,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 12 17 ?_
  decide +kernel

theorem step199788 : Forces 13 101 12 [1,3,0,0,9,5,0,6,11,7,8,2] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step125877 : Forces 13 101 11 [1,3,0,0,9,5,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step199784 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step199785⟩, step199786⟩, True.intro⟩, True.intro⟩, step199787⟩, True.intro⟩, step199788⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step69037 : Forces 13 101 10 [1,3,0,0,9,5,0,6,0,7,8,2] [] Required := by
  refine advance 10 12 ?_ step125877
  decide +kernel

theorem step69038 : Forces 13 101 10 [1,3,0,0,0,5,9,6,0,7,8,2] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step69039 : Forces 13 101 10 [1,3,0,0,0,5,0,6,9,7,8,2] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step32364 : Forces 13 101 9 [1,3,0,0,0,5,0,6,0,7,8,2] [] Required := by
  refine splitGap ?_ step69034 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step69035⟩, step69036⟩, step69037⟩, True.intro⟩, step69038⟩, True.intro⟩, step69039⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step14481 : Forces 13 101 8 [1,3,0,0,0,5,0,6,0,7,0,2] [] Required := by
  refine splitGap ?_ step32358 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step32359⟩, step32360⟩, step32361⟩, True.intro⟩, step32362⟩, True.intro⟩, step32363⟩, True.intro⟩, step32364⟩, True.intro⟩
  decide +kernel

end Pure13L101
