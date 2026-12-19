import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step23705 : Forces 13 101 9 [1,2,0,0,6,0,5,0,7,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c990628f2c518828c2),(1,p 0xcb262924c941c88e628d24418820c2),(1,p 0x3262944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step52968 : Forces 13 101 10 [1,2,8,0,6,0,5,0,7,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c831478a41852082902),(1,p 0x6593149264a0e44731468841842082102),(1,p 0x19314a26420e3c63142908)] ?_
  decide +kernel

theorem step52969 : Forces 13 101 10 [1,2,8,9,6,0,5,0,7,0,0,4] [] Required := by
  refine priced 18 [(1,p 0x6593149324a0e4c83143988),(1,p 0x6593149264a0e4473143188),(1,p 0xc98a51321071e318a)] ?_
  decide +kernel

theorem step52970 : Forces 13 101 10 [1,2,8,0,6,9,5,0,7,0,0,4] [] Required := by
  refine priced 10007 [(556,p 0x32c98a495290712830941478e41872083902),(1111,p 0xcae52924c841c2108),(1111,p 0x1954a5244210)] ?_
  decide +kernel

theorem step52971 : Forces 13 101 10 [1,2,8,0,6,0,5,9,7,0,0,4] [] Required := by
  refine priced 10000 [(400,p 0x32c98a48c5205a8e54931478a41852082902),(400,p 0x32c98a48a520528e4c931478a41852082902),(533,p 0x3252943c63142108),(1467,p 0x64a5282108)] ?_
  decide +kernel

theorem step52972 : Forces 13 101 10 [1,2,8,0,6,0,5,0,7,9,0,4] [] Required := by
  refine priced 10001 [(317,p 0x3262d431692a520e4c831478a41852082902),(1112,p 0x3262d431692a4a0e44731458a41842082102),(158,p 0x192d6a26420e3c73142108),(953,p 0xb5ac318c)] ?_
  decide +kernel

theorem step257341 : Forces 13 101 13 [1,2,8,0,6,0,5,0,7,0,9,4] [12] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c831478a41852082902),(1,p 0x193149264a0e44731468841842082102),(1,p 0x314a26420e3c63142908)] ?_
  decide +kernel

theorem step257342 : Forces 13 101 13 [1,2,8,12,6,0,5,0,7,0,9,4] [] Required := by
  refine priced 18 [(1,p 0x193149324a0e4c83143988),(1,p 0x193149264a0e4473143188),(1,p 0x18a51321071e318a)] ?_
  decide +kernel

theorem step404645 : Forces 13 101 15 [1,2,8,0,6,12,5,0,7,0,9,4] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step404646 : Forces 13 101 15 [1,2,8,14,6,12,5,0,7,0,9,4] [] Required := by
  refine priced 18 [(1,p 0x64c524c928389418420a),(1,p 0x3262924c941c420c),(1,p 0x314a26420e)] ?_
  decide +kernel

theorem step404647 : Forces 13 101 15 [1,2,8,0,6,12,5,14,7,0,9,4] [] Required := by
  refine priced 10 [(1,p 0xc98a48a52078a41852082902)] ?_
  decide +kernel

theorem step404648 : Forces 13 101 15 [1,2,8,0,6,12,5,0,7,14,9,4] [] Required := by
  refine collision 4 7 9 11 23 ?_
  decide +kernel

theorem step350596 : Forces 13 101 14 [1,2,8,0,6,12,5,0,7,0,9,4] [] Required := by
  refine splitGap ?_ step404645 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step404646⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404647⟩, True.intro⟩, step404648⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257343 : Forces 13 101 13 [1,2,8,0,6,12,5,0,7,0,9,4] [] Required := by
  refine advance 10 12 ?_ step350596
  decide +kernel

theorem step257344 : Forces 13 101 13 [1,2,8,0,6,0,5,12,7,0,9,4] [] Required := by
  refine priced 9 [(1,p 0xc98a48a520528e4c831468a41852082902),(1,p 0xa528318c)] ?_
  decide +kernel

theorem step257345 : Forces 13 101 13 [1,2,8,0,6,0,5,0,7,12,9,4] [] Required := by
  refine priced 8 [(1,p 0x2a4a0e44731458a41852082902),(2,p 0x8420318c)] ?_
  decide +kernel

theorem step169684 : Forces 13 101 12 [1,2,8,0,6,0,5,0,7,0,9,4] [] Required := by
  refine splitGap ?_ step257341 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step257342⟩, True.intro⟩, step257343⟩, True.intro⟩, step257344⟩, True.intro⟩, step257345⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103944 : Forces 13 101 11 [1,2,8,0,6,0,5,0,7,0,9,4] [] Required := by
  refine advance 0 3 ?_ step169684
  decide +kernel

theorem step52973 : Forces 13 101 10 [1,2,8,0,6,0,5,0,7,0,9,4] [] Required := by
  refine advance 1 3 ?_ step103944
  decide +kernel

theorem step23706 : Forces 13 101 9 [1,2,8,0,6,0,5,0,7,0,0,4] [] Required := by
  refine splitGap ?_ step52968 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step52969⟩, True.intro⟩, step52970⟩, True.intro⟩, step52971⟩, True.intro⟩, step52972⟩, step52973⟩, True.intro⟩
  decide +kernel

theorem step23707 : Forces 13 101 9 [1,2,0,8,6,0,5,0,7,0,0,4] [] Required := by
  refine priced 9999 [(833,p 0x65931492e520e4c831439882c518828c2),(278,p 0x65931492a4a0e44731439882c518828c2),(556,p 0x5ca528318c)] ?_
  decide +kernel

theorem step52974 : Forces 13 101 10 [1,2,0,0,6,8,5,0,7,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step52975 : Forces 13 101 10 [1,2,9,0,6,8,5,0,7,0,0,4] [] Required := by
  refine priced 10007 [(556,p 0x32c98a495290712830941478e41872083902),(1111,p 0xcae52924c841c2108),(1111,p 0x1954a5244210)] ?_
  decide +kernel

theorem step52976 : Forces 13 101 10 [1,2,0,9,6,8,5,0,7,0,0,4] [] Required := by
  refine priced 4998 [(93,p 0x32c98a499310718830b41452083c718838c2),(35,p 0x32c98a49525071283094144a083c718838c2),(513,p 0xcb262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step52977 : Forces 13 101 10 [1,2,0,0,6,8,5,9,7,0,0,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step103945 : Forces 13 101 11 [1,2,0,0,6,8,5,0,7,9,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step103946 : Forces 13 101 11 [1,2,10,0,6,8,5,0,7,9,0,4] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step103947 : Forces 13 101 11 [1,2,0,10,6,8,5,0,7,9,0,4] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step103948 : Forces 13 101 11 [1,2,0,0,6,8,5,10,7,9,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step103949 : Forces 13 101 11 [1,2,0,0,6,8,5,0,7,9,10,4] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step52978 : Forces 13 101 10 [1,2,0,0,6,8,5,0,7,9,0,4] [] Required := by
  refine splitGap ?_ step103945 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103946⟩, step103947⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103948⟩, True.intro⟩, True.intro⟩, step103949⟩, True.intro⟩
  decide +kernel

theorem step52979 : Forces 13 101 10 [1,2,0,0,6,8,5,0,7,0,9,4] [] Required := by
  refine collision 5 7 10 12 13 ?_
  decide +kernel

theorem step23708 : Forces 13 101 9 [1,2,0,0,6,8,5,0,7,0,0,4] [] Required := by
  refine splitGap ?_ step52974 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52975⟩, step52976⟩, True.intro⟩, True.intro⟩, True.intro⟩, step52977⟩, True.intro⟩, step52978⟩, step52979⟩, True.intro⟩
  decide +kernel

theorem step23709 : Forces 13 101 9 [1,2,0,0,6,0,5,8,7,0,0,4] [] Required := by
  refine priced 9 [(1,p 0x659314916a40a51c992628d2c518828c2)] ?_
  decide +kernel

theorem step52980 : Forces 13 101 10 [1,2,0,0,6,0,5,0,7,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step103950 : Forces 13 101 11 [1,2,9,0,6,0,5,0,7,8,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step103951 : Forces 13 101 11 [1,2,9,10,6,0,5,0,7,8,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step103952 : Forces 13 101 11 [1,2,9,0,6,10,5,0,7,8,0,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step103953 : Forces 13 101 11 [1,2,9,0,6,0,5,10,7,8,0,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step103954 : Forces 13 101 11 [1,2,9,0,6,0,5,0,7,8,10,4] [] Required := by
  refine priced 10001 [(556,p 0x2a520e44731468a41852082902),(555,p 0x2a4a0e3c731458841842082102),(1111,p 0x26420e3c73142908)] ?_
  decide +kernel

theorem step52981 : Forces 13 101 10 [1,2,9,0,6,0,5,0,7,8,0,4] [] Required := by
  refine splitGap ?_ step103950 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103951⟩, True.intro⟩, step103952⟩, True.intro⟩, step103953⟩, True.intro⟩, True.intro⟩, step103954⟩, True.intro⟩
  decide +kernel

theorem step52982 : Forces 13 101 10 [1,2,0,9,6,0,5,0,7,8,0,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step52983 : Forces 13 101 10 [1,2,0,0,6,9,5,0,7,8,0,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step52984 : Forces 13 101 10 [1,2,0,0,6,0,5,9,7,8,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step103955 : Forces 13 101 11 [1,2,0,0,6,0,5,0,7,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step103956 : Forces 13 101 11 [1,2,10,0,6,0,5,0,7,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step103957 : Forces 13 101 11 [1,2,0,10,6,0,5,0,7,8,9,4] [] Required := by
  refine priced 10000 [(741,p 0x2e520e4c831439882c518828c2),(370,p 0x2a520e44731439882c518828c2)] ?_
  decide +kernel

theorem step103958 : Forces 13 101 11 [1,2,0,0,6,10,5,0,7,8,9,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step103959 : Forces 13 101 11 [1,2,0,0,6,0,5,10,7,8,9,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step52985 : Forces 13 101 10 [1,2,0,0,6,0,5,0,7,8,9,4] [] Required := by
  refine splitGap ?_ step103955 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103956⟩, step103957⟩, True.intro⟩, step103958⟩, True.intro⟩, step103959⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23710 : Forces 13 101 9 [1,2,0,0,6,0,5,0,7,8,0,4] [] Required := by
  refine splitGap ?_ step52980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52981⟩, step52982⟩, True.intro⟩, step52983⟩, True.intro⟩, step52984⟩, True.intro⟩, True.intro⟩, step52985⟩, True.intro⟩
  decide +kernel

theorem step52986 : Forces 13 101 10 [1,2,0,0,6,0,5,0,7,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c990628f2c518828c2),(1,p 0x3262924c941c88e628d24418820c2),(1,p 0x62944c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step52987 : Forces 13 101 10 [1,2,9,0,6,0,5,0,7,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step52988 : Forces 13 101 10 [1,2,0,9,6,0,5,0,7,0,8,4] [] Required := by
  refine priced 9 [(1,p 0x1931492a520e4c831439882c518828c2)] ?_
  decide +kernel

theorem step103960 : Forces 13 101 11 [1,2,0,0,6,9,5,0,7,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step103961 : Forces 13 101 11 [1,2,10,0,6,9,5,0,7,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103962 : Forces 13 101 11 [1,2,0,10,6,9,5,0,7,0,8,4] [] Required := by
  refine priced 33 [(1,p 0xc98a49931071483094144a083c718838c2),(2,p 0x64c524a928389418420a2c518828c2),(6,p 0x5294)] ?_
  decide +kernel

theorem step103963 : Forces 13 101 11 [1,2,0,0,6,9,5,10,7,0,8,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step169685 : Forces 13 101 12 [1,2,0,0,6,9,5,0,7,10,8,4] [11] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step169686 : Forces 13 101 12 [1,2,11,0,6,9,5,0,7,10,8,4] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step169687 : Forces 13 101 12 [1,2,0,11,6,9,5,0,7,10,8,4] [] Required := by
  refine collision 3 5 8 10 17 ?_
  decide +kernel

theorem step169688 : Forces 13 101 12 [1,2,0,0,6,9,5,11,7,10,8,4] [] Required := by
  refine collision 7 9 9 11 18 ?_
  decide +kernel

theorem step103964 : Forces 13 101 11 [1,2,0,0,6,9,5,0,7,10,8,4] [] Required := by
  refine splitGap ?_ step169685 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169686⟩, step169687⟩, True.intro⟩, True.intro⟩, True.intro⟩, step169688⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52989 : Forces 13 101 10 [1,2,0,0,6,9,5,0,7,0,8,4] [] Required := by
  refine splitGap ?_ step103960 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103961⟩, step103962⟩, True.intro⟩, True.intro⟩, True.intro⟩, step103963⟩, True.intro⟩, step103964⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step52990 : Forces 13 101 10 [1,2,0,0,6,0,5,9,7,0,8,4] [] Required := by
  refine priced 9999 [(952,p 0x19314918a40a51c992628f2c518828c2),(477,p 0x294a0c63091c318818c2)] ?_
  decide +kernel

theorem step103965 : Forces 13 101 11 [1,2,0,0,6,0,5,0,7,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step103966 : Forces 13 101 11 [1,2,10,0,6,0,5,0,7,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103967 : Forces 13 101 11 [1,2,0,10,6,0,5,0,7,9,8,4] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step103968 : Forces 13 101 11 [1,2,0,0,6,10,5,0,7,9,8,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step103969 : Forces 13 101 11 [1,2,0,0,6,0,5,10,7,9,8,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step52991 : Forces 13 101 10 [1,2,0,0,6,0,5,0,7,9,8,4] [] Required := by
  refine splitGap ?_ step103965 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103966⟩, step103967⟩, True.intro⟩, step103968⟩, True.intro⟩, step103969⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23711 : Forces 13 101 9 [1,2,0,0,6,0,5,0,7,0,8,4] [] Required := by
  refine splitGap ?_ step52986 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52987⟩, step52988⟩, True.intro⟩, step52989⟩, True.intro⟩, step52990⟩, True.intro⟩, step52991⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10842 : Forces 13 101 8 [1,2,0,0,6,0,5,0,7,0,0,4] [] Required := by
  refine splitGap ?_ step23705 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23706⟩, step23707⟩, True.intro⟩, step23708⟩, True.intro⟩, step23709⟩, True.intro⟩, step23710⟩, step23711⟩, True.intro⟩
  decide +kernel

theorem step23712 : Forces 13 101 9 [1,2,0,0,6,0,5,0,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c990628f2c518828c2),(1,p 0xc98b5194c941c88e628d24418820c2),(1,p 0xc98b5134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step23713 : Forces 13 101 9 [1,2,8,0,6,0,5,0,0,7,0,4] [] Required := by
  refine priced 10 [(1,p 0x64c5a8caa520e44831468a41852082902),(1,p 0x64c5a8aa2420e3c63142108)] ?_
  decide +kernel

theorem step23714 : Forces 13 101 9 [1,2,0,8,6,0,5,0,0,7,0,4] [] Required := by
  refine priced 9 [(1,p 0x64c5a8cae520e44831439882c518828c2),(1,p 0xb5ac318c)] ?_
  decide +kernel

theorem step23715 : Forces 13 101 9 [1,2,0,0,6,8,5,0,0,7,0,4] [] Required := by
  refine priced 9999 [(370,p 0x64c5a8cb2620e29061482913c718838c2),(371,p 0x19316a2e990838d1c318818c2),(370,p 0x19316a2a990838d1c318818c2),(741,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step52992 : Forces 13 101 10 [1,2,0,0,6,0,5,8,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step52993 : Forces 13 101 10 [1,2,9,0,6,0,5,8,0,7,0,4] [] Required := by
  refine priced 10000 [(1017,p 0x3262d464a4a0524e44831468a41852082902),(339,p 0x19316a2a4a503c63142108),(508,p 0x64b5a84a523c63142108),(339,p 0xc96b5094a4318c)] ?_
  decide +kernel

theorem step52994 : Forces 13 101 10 [1,2,0,9,6,0,5,8,0,7,0,4] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2)] ?_
  decide +kernel

theorem step52995 : Forces 13 101 10 [1,2,0,0,6,9,5,8,0,7,0,4] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e29261492913c718838c2),(1000,p 0x64c5a8a92940d1c318818c2),(334,p 0x64c5a8a92940b1c318818c2),(333,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step52996 : Forces 13 101 10 [1,2,0,0,6,0,5,8,9,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step52997 : Forces 13 101 10 [1,2,0,0,6,0,5,8,0,7,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step23716 : Forces 13 101 9 [1,2,0,0,6,0,5,8,0,7,0,4] [] Required := by
  refine splitGap ?_ step52992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52993⟩, step52994⟩, True.intro⟩, step52995⟩, True.intro⟩, True.intro⟩, step52996⟩, True.intro⟩, step52997⟩, True.intro⟩
  decide +kernel

theorem step52998 : Forces 13 101 10 [1,2,0,0,6,0,5,0,8,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c990628f2c518828c2),(1,p 0x64c5a862d24c941c88e628d24418820c2),(1,p 0x3262d44c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step103970 : Forces 13 101 11 [1,2,9,0,6,0,5,0,8,7,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c831478a41852082902),(1,p 0x3262d43169264a0e44731468841842082102),(1,p 0x19316a26420e3c63142908)] ?_
  decide +kernel

theorem step103971 : Forces 13 101 11 [1,2,9,10,6,0,5,0,8,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e4c83143988),(1,p 0x3262d43169264a0e4473143188),(1,p 0xc98b51321071e318a)] ?_
  decide +kernel

theorem step103972 : Forces 13 101 11 [1,2,9,0,6,10,5,0,8,7,0,4] [] Required := by
  refine collision 5 7 8 10 15 ?_
  decide +kernel

theorem step103973 : Forces 13 101 11 [1,2,9,0,6,0,5,10,8,7,0,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step103974 : Forces 13 101 11 [1,2,9,0,6,0,5,0,8,7,10,4] [] Required := by
  refine priced 10001 [(556,p 0x2a520e44731468a41852082902),(555,p 0x2a4a0e3c731458841842082102),(1111,p 0x26420e3c73142908)] ?_
  decide +kernel

theorem step52999 : Forces 13 101 10 [1,2,9,0,6,0,5,0,8,7,0,4] [] Required := by
  refine splitGap ?_ step103970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step103971⟩, True.intro⟩, step103972⟩, True.intro⟩, step103973⟩, True.intro⟩, True.intro⟩, step103974⟩, True.intro⟩
  decide +kernel

theorem step53000 : Forces 13 101 10 [1,2,0,9,6,0,5,0,8,7,0,4] [] Required := by
  refine collision 3 5 8 10 15 ?_
  decide +kernel

theorem step53001 : Forces 13 101 10 [1,2,0,0,6,9,5,0,8,7,0,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step53002 : Forces 13 101 10 [1,2,0,0,6,0,5,9,8,7,0,4] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step103975 : Forces 13 101 11 [1,2,0,0,6,0,5,0,8,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step103976 : Forces 13 101 11 [1,2,10,0,6,0,5,0,8,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step103977 : Forces 13 101 11 [1,2,0,10,6,0,5,0,8,7,9,4] [] Required := by
  refine collision 3 5 9 11 16 ?_
  decide +kernel

theorem step103978 : Forces 13 101 11 [1,2,0,0,6,10,5,0,8,7,9,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step103979 : Forces 13 101 11 [1,2,0,0,6,0,5,10,8,7,9,4] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step53003 : Forces 13 101 10 [1,2,0,0,6,0,5,0,8,7,9,4] [] Required := by
  refine splitGap ?_ step103975 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103976⟩, step103977⟩, True.intro⟩, step103978⟩, True.intro⟩, step103979⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23717 : Forces 13 101 9 [1,2,0,0,6,0,5,0,8,7,0,4] [] Required := by
  refine splitGap ?_ step52998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step52999⟩, step53000⟩, True.intro⟩, step53001⟩, True.intro⟩, step53002⟩, True.intro⟩, True.intro⟩, step53003⟩, True.intro⟩
  decide +kernel

theorem step53004 : Forces 13 101 10 [1,2,0,0,6,0,5,0,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c990628f2c518828c2),(1,p 0x194c941c88e628d24418820c2),(1,p 0x134c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step53005 : Forces 13 101 10 [1,2,9,0,6,0,5,0,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step53006 : Forces 13 101 10 [1,2,0,9,6,0,5,0,0,7,8,4] [] Required := by
  refine collision 3 5 9 11 15 ?_
  decide +kernel

theorem step53007 : Forces 13 101 10 [1,2,0,0,6,9,5,0,0,7,8,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step103980 : Forces 13 101 11 [1,2,0,0,6,0,5,9,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c990628f2c518828c2),(1,p 0xc92940949c88e628d24418820c2),(1,p 0x4c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step103981 : Forces 13 101 11 [1,2,10,0,6,0,5,9,0,7,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step169689 : Forces 13 101 12 [1,2,0,10,6,0,5,9,0,7,8,4] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step169690 : Forces 13 101 12 [1,2,11,10,6,0,5,9,0,7,8,4] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step169691 : Forces 13 101 12 [1,2,0,10,6,11,5,9,0,7,8,4] [] Required := by
  refine collision 3 5 5 7 16 ?_
  decide +kernel

theorem step169692 : Forces 13 101 12 [1,2,0,10,6,0,5,9,11,7,8,4] [] Required := by
  refine priced 18 [(1,p 0x4c831439882c518828c2),(1,p 0x447314318824418820c2),(1,p 0x1e318a1c318818c2)] ?_
  decide +kernel

theorem step103982 : Forces 13 101 11 [1,2,0,10,6,0,5,9,0,7,8,4] [] Required := by
  refine splitGap ?_ step169689 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step169690⟩, True.intro⟩, True.intro⟩, step169691⟩, True.intro⟩, True.intro⟩, step169692⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103983 : Forces 13 101 11 [1,2,0,0,6,10,5,9,0,7,8,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step103984 : Forces 13 101 11 [1,2,0,0,6,0,5,9,10,7,8,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step53008 : Forces 13 101 10 [1,2,0,0,6,0,5,9,0,7,8,4] [] Required := by
  refine splitGap ?_ step103980 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103981⟩, step103982⟩, True.intro⟩, step103983⟩, True.intro⟩, True.intro⟩, step103984⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step103985 : Forces 13 101 11 [1,2,0,0,6,0,5,0,9,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c990628f2c518828c2),(1,p 0x4c941c88e628d24418820c2),(1,p 0x4c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step103986 : Forces 13 101 11 [1,2,10,0,6,0,5,0,9,7,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step103987 : Forces 13 101 11 [1,2,0,10,6,0,5,0,9,7,8,4] [] Required := by
  refine collision 3 5 8 10 16 ?_
  decide +kernel

theorem step103988 : Forces 13 101 11 [1,2,0,0,6,10,5,0,9,7,8,4] [] Required := by
  refine collision 5 7 9 11 15 ?_
  decide +kernel

theorem step103989 : Forces 13 101 11 [1,2,0,0,6,0,5,10,9,7,8,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step53009 : Forces 13 101 10 [1,2,0,0,6,0,5,0,9,7,8,4] [] Required := by
  refine splitGap ?_ step103985 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step103986⟩, step103987⟩, True.intro⟩, step103988⟩, True.intro⟩, step103989⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23718 : Forces 13 101 9 [1,2,0,0,6,0,5,0,0,7,8,4] [] Required := by
  refine splitGap ?_ step53004 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53005⟩, step53006⟩, True.intro⟩, step53007⟩, True.intro⟩, step53008⟩, step53009⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10843 : Forces 13 101 8 [1,2,0,0,6,0,5,0,0,7,0,4] [] Required := by
  refine splitGap ?_ step23712 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23713⟩, step23714⟩, True.intro⟩, step23715⟩, True.intro⟩, step23716⟩, step23717⟩, True.intro⟩, step23718⟩, True.intro⟩
  decide +kernel

end Pure13L101
