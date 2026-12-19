import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step10845 : Forces 13 101 8 [1,2,0,0,0,6,5,0,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1965964941c4a0c44f2c518828c2),(1,p 0x196594c941c420c3cd24418820c2),(1,p 0xcb29a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step10846 : Forces 13 101 8 [1,2,7,0,0,6,5,0,0,0,0,4] [] Required := by
  refine priced 10001 [(26,p 0xcb2cb2520e29062678e41872083902),(233,p 0xcb2caa520e25062258841842082102),(1684,p 0xcb2aa6420e21061e58841842082102),(829,p 0x6554c8420314a)] ?_
  decide +kernel

theorem step23726 : Forces 13 101 9 [1,2,0,7,0,6,5,0,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e25062239482c518828c2),(1,p 0xcb2ca64a0e21061e314824418820c2),(1,p 0x6594d321071a29481c318818c2)] ?_
  decide +kernel

theorem step23727 : Forces 13 101 9 [1,2,8,7,0,6,5,0,0,0,0,4] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step23728 : Forces 13 101 9 [1,2,0,7,8,6,5,0,0,0,0,4] [] Required := by
  refine priced 15 [(1,p 0x6596592d0714830941442083c718838c2)] ?_
  decide +kernel

theorem step23729 : Forces 13 101 9 [1,2,0,7,0,6,5,8,0,0,0,4] [] Required := by
  refine priced 10002 [(833,p 0x6595ca4a04a4e252622394824418820c2),(834,p 0x32caa525025271e314824418820c2),(833,p 0x2e5294)] ?_
  decide +kernel

theorem step23730 : Forces 13 101 9 [1,2,0,7,0,6,5,0,8,0,0,4] [] Required := by
  refine priced 10002 [(476,p 0x65931492a520e25062239482c518828c2),(476,p 0x65931492a4a0e25061e394824418820c2),(477,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step53040 : Forces 13 101 10 [1,2,0,7,0,6,5,0,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step53041 : Forces 13 101 10 [1,2,9,7,0,6,5,0,0,8,0,4] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step53042 : Forces 13 101 10 [1,2,0,7,9,6,5,0,0,8,0,4] [] Required := by
  refine priced 10002 [(139,p 0x3262d46592d07148309414420834618830c2),(417,p 0x3262d46572907128308414420834618830c2),(555,p 0xc98b51954941c420c24418820c2)] ?_
  decide +kernel

theorem step53043 : Forces 13 101 10 [1,2,0,7,0,6,5,9,0,8,0,4] [] Required := by
  refine priced 10002 [(833,p 0x3262d45ca4a04a4e252622394824418820c2),(834,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step53044 : Forces 13 101 10 [1,2,0,7,0,6,5,0,9,8,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step104055 : Forces 13 101 11 [1,2,0,7,0,6,5,0,0,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step104056 : Forces 13 101 11 [1,2,10,7,0,6,5,0,0,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step104057 : Forces 13 101 11 [1,2,0,7,10,6,5,0,0,8,9,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step104058 : Forces 13 101 11 [1,2,0,7,0,6,5,10,0,8,9,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step104059 : Forces 13 101 11 [1,2,0,7,0,6,5,0,10,8,9,4] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step53045 : Forces 13 101 10 [1,2,0,7,0,6,5,0,0,8,9,4] [] Required := by
  refine splitGap ?_ step104055 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104056⟩, True.intro⟩, step104057⟩, True.intro⟩, True.intro⟩, step104058⟩, step104059⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23731 : Forces 13 101 9 [1,2,0,7,0,6,5,0,0,8,0,4] [] Required := by
  refine splitGap ?_ step53040 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53041⟩, True.intro⟩, step53042⟩, True.intro⟩, True.intro⟩, step53043⟩, step53044⟩, True.intro⟩, step53045⟩, True.intro⟩
  decide +kernel

theorem step53046 : Forces 13 101 10 [1,2,0,7,0,6,5,0,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e25062239482c518828c2),(1,p 0x32ca64a0e21061e314824418820c2),(1,p 0x194d321071a29481c318818c2)] ?_
  decide +kernel

theorem step53047 : Forces 13 101 10 [1,2,9,7,0,6,5,0,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step53048 : Forces 13 101 10 [1,2,0,7,9,6,5,0,0,0,8,4] [] Required := by
  refine priced 147 [(1,p 0x19659310718830b41452083c718838c2),(6,p 0x196592d0714830941442083c718838c2),(7,p 0x6594c941c420c24418820c2)] ?_
  decide +kernel

theorem step104060 : Forces 13 101 11 [1,2,0,7,0,6,5,9,0,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step104061 : Forces 13 101 11 [1,2,10,7,0,6,5,9,0,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step104062 : Forces 13 101 11 [1,2,0,7,10,6,5,9,0,0,8,4] [] Required := by
  refine priced 9999 [(417,p 0x659312816938a4984a4a3c718838c2),(416,p 0x32c96940a49c4a4c2c518828c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step104063 : Forces 13 101 11 [1,2,0,7,0,6,5,9,10,0,8,4] [] Required := by
  refine priced 9996 [(333,p 0xc98a48c5205a8e294626414834618830c2),(1000,p 0x325a9229481e314824418820c2)] ?_
  decide +kernel

theorem step350603 : Forces 13 101 14 [1,2,0,7,0,6,5,9,0,10,8,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step350604 : Forces 13 101 14 [1,2,13,7,0,6,5,9,0,10,8,4] [] Required := by
  refine collision 1 4 9 12 22 ?_
  decide +kernel

theorem step350605 : Forces 13 101 14 [1,2,0,7,13,6,5,9,0,10,8,4] [] Required := by
  refine collision 3 5 5 8 20 ?_
  decide +kernel

theorem step350606 : Forces 13 101 14 [1,2,0,7,0,6,5,9,13,10,8,4] [] Required := by
  refine collision 7 9 9 12 22 ?_
  decide +kernel

theorem step257382 : Forces 13 101 13 [1,2,0,7,0,6,5,9,0,10,8,4] [] Required := by
  refine splitGap ?_ step350603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350604⟩, True.intro⟩, step350605⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350606⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169702 : Forces 13 101 12 [1,2,0,7,0,6,5,9,0,10,8,4] [] Required := by
  refine advance 10 12 ?_ step257382
  decide +kernel

theorem step104064 : Forces 13 101 11 [1,2,0,7,0,6,5,9,0,10,8,4] [] Required := by
  refine advance 5 7 ?_ step169702
  decide +kernel

theorem step53049 : Forces 13 101 10 [1,2,0,7,0,6,5,9,0,0,8,4] [] Required := by
  refine splitGap ?_ step104060 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104061⟩, True.intro⟩, step104062⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104063⟩, step104064⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53050 : Forces 13 101 10 [1,2,0,7,0,6,5,0,9,0,8,4] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step104065 : Forces 13 101 11 [1,2,0,7,0,6,5,0,0,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step104066 : Forces 13 101 11 [1,2,10,7,0,6,5,0,0,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step104067 : Forces 13 101 11 [1,2,0,7,10,6,5,0,0,9,8,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step104068 : Forces 13 101 11 [1,2,0,7,0,6,5,10,0,9,8,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step104069 : Forces 13 101 11 [1,2,0,7,0,6,5,0,10,9,8,4] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step53051 : Forces 13 101 10 [1,2,0,7,0,6,5,0,0,9,8,4] [] Required := by
  refine splitGap ?_ step104065 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104066⟩, True.intro⟩, step104067⟩, True.intro⟩, True.intro⟩, step104068⟩, step104069⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23732 : Forces 13 101 9 [1,2,0,7,0,6,5,0,0,0,8,4] [] Required := by
  refine splitGap ?_ step53046 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53047⟩, True.intro⟩, step53048⟩, True.intro⟩, True.intro⟩, step53049⟩, step53050⟩, step53051⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10847 : Forces 13 101 8 [1,2,0,7,0,6,5,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step23726 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23727⟩, True.intro⟩, step23728⟩, True.intro⟩, True.intro⟩, step23729⟩, step23730⟩, step23731⟩, step23732⟩, True.intro⟩
  decide +kernel

theorem step23733 : Forces 13 101 9 [1,2,0,0,7,6,5,0,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2cb24a0e250610828f2c518828c2),(1,p 0x659653250710830d24418820c2),(1,p 0x32ca6990838b1c318818c2)] ?_
  decide +kernel

theorem step23734 : Forces 13 101 9 [1,2,8,0,7,6,5,0,0,0,0,4] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step23735 : Forces 13 101 9 [1,2,0,8,7,6,5,0,0,0,0,4] [] Required := by
  refine priced 15 [(1,p 0x6596592d0714830941442083c718838c2)] ?_
  decide +kernel

theorem step23736 : Forces 13 101 9 [1,2,0,0,7,6,5,8,0,0,0,4] [] Required := by
  refine collision 4 6 6 8 13 ?_
  decide +kernel

theorem step23737 : Forces 13 101 9 [1,2,0,0,7,6,5,0,8,0,0,4] [] Required := by
  refine priced 10000 [(238,p 0x659314932620e29061482913c718838c2),(238,p 0x6593149325a0e29061282913c718838c2),(476,p 0x1964a524990838b1c318818c2),(477,p 0x1964a524890838b1c318818c2)] ?_
  decide +kernel

theorem step23738 : Forces 13 101 9 [1,2,0,0,7,6,5,0,0,8,0,4] [] Required := by
  refine priced 9999 [(370,p 0x64c5a8cb2620e29061482913c718838c2),(371,p 0x19316a2e990838d1c318818c2),(370,p 0x19316a2a990838d1c318818c2),(741,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step53052 : Forces 13 101 10 [1,2,0,0,7,6,5,0,0,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32cb24a0e250610828f2c518828c2),(1,p 0x19653250710830d24418820c2),(1,p 0xca6990838b1c318818c2)] ?_
  decide +kernel

theorem step53053 : Forces 13 101 10 [1,2,9,0,7,6,5,0,0,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step53054 : Forces 13 101 10 [1,2,0,9,7,6,5,0,0,0,8,4] [] Required := by
  refine priced 147 [(1,p 0x19659310718830b41452083c718838c2),(6,p 0x196592d0714830941442083c718838c2),(7,p 0x6594c941c420c24418820c2)] ?_
  decide +kernel

theorem step53055 : Forces 13 101 10 [1,2,0,0,7,6,5,9,0,0,8,4] [] Required := by
  refine priced 10006 [(417,p 0x1964c4a0624e2d261492933c718838c2),(1250,p 0x32992940b1c318818c2)] ?_
  decide +kernel

theorem step104070 : Forces 13 101 11 [1,2,0,0,7,6,5,0,9,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step104071 : Forces 13 101 11 [1,2,10,0,7,6,5,0,9,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step104072 : Forces 13 101 11 [1,2,0,10,7,6,5,0,9,0,8,4] [] Required := by
  refine priced 33 [(1,p 0xc98a49931071483094144a083c718838c2),(2,p 0x64c524a928389418420a2c518828c2),(6,p 0x5294)] ?_
  decide +kernel

theorem step104073 : Forces 13 101 11 [1,2,0,0,7,6,5,10,9,0,8,4] [] Required := by
  refine priced 9999 [(230,p 0x64c5246290314716a3133c718838c2),(919,p 0x19314914a40d24418820c2),(345,p 0x14a5091c318818c2)] ?_
  decide +kernel

theorem step104074 : Forces 13 101 11 [1,2,0,0,7,6,5,0,9,10,8,4] [] Required := by
  refine collision 4 7 9 11 18 ?_
  decide +kernel

theorem step53056 : Forces 13 101 10 [1,2,0,0,7,6,5,0,9,0,8,4] [] Required := by
  refine splitGap ?_ step104070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104071⟩, step104072⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104073⟩, True.intro⟩, step104074⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53057 : Forces 13 101 10 [1,2,0,0,7,6,5,0,0,9,8,4] [] Required := by
  refine priced 9 [(1,p 0x5d3210710830d1c318818c2),(1,p 0x2a990838d1c318818c2),(1,p 0x2a890838d1c318818c2)] ?_
  decide +kernel

theorem step23739 : Forces 13 101 9 [1,2,0,0,7,6,5,0,0,0,8,4] [] Required := by
  refine splitGap ?_ step53052 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53053⟩, step53054⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53055⟩, step53056⟩, step53057⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10848 : Forces 13 101 8 [1,2,0,0,7,6,5,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step23733 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23734⟩, step23735⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23736⟩, step23737⟩, step23738⟩, step23739⟩, True.intro⟩
  decide +kernel

theorem step23740 : Forces 13 101 9 [1,2,0,0,0,6,5,7,0,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c4a4c44f2c518828c2),(1,p 0x6596494a04a4e3cd24418820c2),(1,p 0x32ca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step23741 : Forces 13 101 9 [1,2,8,0,0,6,5,7,0,0,0,4] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step23742 : Forces 13 101 9 [1,2,0,8,0,6,5,7,0,0,0,4] [] Required := by
  refine priced 10002 [(833,p 0x6595ca4a04a4e252622394824418820c2),(834,p 0x32caa525025271e314824418820c2),(833,p 0x2e5294)] ?_
  decide +kernel

theorem step23743 : Forces 13 101 9 [1,2,0,0,8,6,5,7,0,0,0,4] [] Required := by
  refine priced 10002 [(152,p 0x65964c4a0624e312616929344818840c2),(101,p 0x65964c4a0624e2d2614929344818840c2),(151,p 0x65964c4a0624e2d2614929334618830c2),(1212,p 0xcb2992940b1c318818c2)] ?_
  decide +kernel

theorem step23744 : Forces 13 101 9 [1,2,0,0,0,6,5,7,8,0,0,4] [] Required := by
  refine priced 10002 [(250,p 0x659314918a40b51c528c4d13c618830c2),(438,p 0x659314916a40a51c528c4cd24418820c2),(187,p 0xcb262923cd24418820c2),(500,p 0xcae52923cb24418820c2)] ?_
  decide +kernel

theorem step53058 : Forces 13 101 10 [1,2,0,0,0,6,5,7,0,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step53059 : Forces 13 101 10 [1,2,9,0,0,6,5,7,0,8,0,4] [] Required := by
  refine collision 0 3 6 8 12 ?_
  decide +kernel

theorem step53060 : Forces 13 101 10 [1,2,0,9,0,6,5,7,0,8,0,4] [] Required := by
  refine priced 10002 [(833,p 0x3262d45ca4a04a4e252622394824418820c2),(834,p 0x19316a2a525025271e314824418820c2)] ?_
  decide +kernel

theorem step53061 : Forces 13 101 10 [1,2,0,0,9,6,5,7,0,8,0,4] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e29261492913c718838c2),(1000,p 0x64c5a8a92940d1c318818c2),(334,p 0x64c5a8a92940b1c318818c2),(333,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step53062 : Forces 13 101 10 [1,2,0,0,0,6,5,7,9,8,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step104075 : Forces 13 101 11 [1,2,0,0,0,6,5,7,0,8,9,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step104076 : Forces 13 101 11 [1,2,10,0,0,6,5,7,0,8,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step404649 : Forces 13 101 15 [1,2,0,10,0,6,5,7,0,8,9,4] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step404650 : Forces 13 101 15 [1,2,14,10,0,6,5,7,0,8,9,4] [] Required := by
  refine collision 0 3 9 11 17 ?_
  decide +kernel

theorem step404651 : Forces 13 101 15 [1,2,0,10,14,6,5,7,0,8,9,4] [] Required := by
  refine priced 10002 [(833,p 0xb94940949c4a4c24418820c2),(834,p 0x54a4a04a4e24418820c2)] ?_
  decide +kernel

theorem step404652 : Forces 13 101 15 [1,2,0,10,0,6,5,7,14,8,9,4] [] Required := by
  refine collision 7 9 9 12 21 ?_
  decide +kernel

theorem step350607 : Forces 13 101 14 [1,2,0,10,0,6,5,7,0,8,9,4] [] Required := by
  refine splitGap ?_ step404649 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step404650⟩, True.intro⟩, step404651⟩, True.intro⟩, True.intro⟩, True.intro⟩, step404652⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step257383 : Forces 13 101 13 [1,2,0,10,0,6,5,7,0,8,9,4] [] Required := by
  refine advance 10 12 ?_ step350607
  decide +kernel

theorem step169703 : Forces 13 101 12 [1,2,0,10,0,6,5,7,0,8,9,4] [] Required := by
  refine advance 6 8 ?_ step257383
  decide +kernel

theorem step104077 : Forces 13 101 11 [1,2,0,10,0,6,5,7,0,8,9,4] [] Required := by
  refine advance 5 7 ?_ step169703
  decide +kernel

theorem step104078 : Forces 13 101 11 [1,2,0,0,10,6,5,7,0,8,9,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step104079 : Forces 13 101 11 [1,2,0,0,0,6,5,7,10,8,9,4] [] Required := by
  refine collision 7 9 9 11 17 ?_
  decide +kernel

theorem step53063 : Forces 13 101 10 [1,2,0,0,0,6,5,7,0,8,9,4] [] Required := by
  refine splitGap ?_ step104075 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104076⟩, step104077⟩, step104078⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104079⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23745 : Forces 13 101 9 [1,2,0,0,0,6,5,7,0,8,0,4] [] Required := by
  refine splitGap ?_ step53058 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53059⟩, step53060⟩, step53061⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53062⟩, True.intro⟩, step53063⟩, True.intro⟩
  decide +kernel

theorem step23746 : Forces 13 101 9 [1,2,0,0,0,6,5,7,0,0,8,4] [] Required := by
  refine collision 6 8 10 12 12 ?_
  decide +kernel

theorem step10849 : Forces 13 101 8 [1,2,0,0,0,6,5,7,0,0,0,4] [] Required := by
  refine splitGap ?_ step23740 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23741⟩, step23742⟩, step23743⟩, True.intro⟩, True.intro⟩, True.intro⟩, step23744⟩, step23745⟩, step23746⟩, True.intro⟩
  decide +kernel

theorem step23747 : Forces 13 101 9 [1,2,0,0,0,6,5,0,7,0,0,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2629264941c4a0c44f2c518828c2),(1,p 0xcb262924c941c420c3cd24418820c2),(1,p 0x19314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step23748 : Forces 13 101 9 [1,2,8,0,0,6,5,0,7,0,0,4] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step23749 : Forces 13 101 9 [1,2,0,8,0,6,5,0,7,0,0,4] [] Required := by
  refine priced 10002 [(476,p 0x65931492a520e25062239482c518828c2),(476,p 0x65931492a4a0e25061e394824418820c2),(477,p 0x6593149264a0e21061e314824418820c2)] ?_
  decide +kernel

theorem step53064 : Forces 13 101 10 [1,2,0,0,8,6,5,0,7,0,0,4] [9] Required := by
  refine priced 18 [(1,p 0x6593149324a0e250610828f2c518828c2),(1,p 0x32c98a493250710830d24418820c2),(1,p 0x64c528990838b1c318818c2)] ?_
  decide +kernel

theorem step53065 : Forces 13 101 10 [1,2,9,0,8,6,5,0,7,0,0,4] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step53066 : Forces 13 101 10 [1,2,0,9,8,6,5,0,7,0,0,4] [] Required := by
  refine priced 4998 [(93,p 0x32c98a499310718830b41452083c718838c2),(35,p 0x32c98a49525071283094144a083c718838c2),(513,p 0xcb262924c941c420c24418820c2)] ?_
  decide +kernel

theorem step53067 : Forces 13 101 10 [1,2,0,0,8,6,5,9,7,0,0,4] [] Required := by
  refine collision 4 6 6 8 14 ?_
  decide +kernel

theorem step104080 : Forces 13 101 11 [1,2,0,0,8,6,5,0,7,9,0,4] [10] Required := by
  refine priced 18 [(1,p 0x3262d43169324a0e250610828f2c518828c2),(1,p 0x19316a18b493250710830d24418820c2),(1,p 0x64c5a8990838b1c318818c2)] ?_
  decide +kernel

theorem step104081 : Forces 13 101 11 [1,2,10,0,8,6,5,0,7,9,0,4] [] Required := by
  refine priced 1 [(1,p 0x16b5884202108)] ?_
  decide +kernel

theorem step104082 : Forces 13 101 11 [1,2,0,10,8,6,5,0,7,9,0,4] [] Required := by
  refine priced 9 [(1,p 0xc98b50c5a4a948389418420a2c518828c2)] ?_
  decide +kernel

theorem step104083 : Forces 13 101 11 [1,2,0,0,8,6,5,10,7,9,0,4] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b40f2c518828c2),(1,p 0x19316a18b48d24418820c2),(1,p 0xc98b50b1c318818c2)] ?_
  decide +kernel

theorem step104084 : Forces 13 101 11 [1,2,0,0,8,6,5,0,7,9,10,4] [] Required := by
  refine collision 4 6 10 12 14 ?_
  decide +kernel

theorem step53068 : Forces 13 101 10 [1,2,0,0,8,6,5,0,7,9,0,4] [] Required := by
  refine splitGap ?_ step104080 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104081⟩, step104082⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104083⟩, True.intro⟩, True.intro⟩, step104084⟩, True.intro⟩
  decide +kernel

theorem step104085 : Forces 13 101 11 [1,2,0,0,8,6,5,0,7,0,9,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step104086 : Forces 13 101 11 [1,2,10,0,8,6,5,0,7,0,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step104087 : Forces 13 101 11 [1,2,0,10,8,6,5,0,7,0,9,4] [] Required := by
  refine priced 33 [(1,p 0xc98a49931071483094144a083c718838c2),(2,p 0x64c524a928389418420a2c518828c2),(6,p 0x5294)] ?_
  decide +kernel

theorem step104088 : Forces 13 101 11 [1,2,0,0,8,6,5,10,7,0,9,4] [] Required := by
  refine priced 18 [(1,p 0x19314918a40f2c518828c2),(1,p 0xc98a48d24418820c2),(1,p 0x18a50b1c318818c2)] ?_
  decide +kernel

theorem step104089 : Forces 13 101 11 [1,2,0,0,8,6,5,0,7,10,9,4] [] Required := by
  refine collision 4 7 9 11 19 ?_
  decide +kernel

theorem step53069 : Forces 13 101 10 [1,2,0,0,8,6,5,0,7,0,9,4] [] Required := by
  refine splitGap ?_ step104085 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104086⟩, step104087⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104088⟩, True.intro⟩, step104089⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23750 : Forces 13 101 9 [1,2,0,0,8,6,5,0,7,0,0,4] [] Required := by
  refine splitGap ?_ step53064 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53065⟩, step53066⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53067⟩, True.intro⟩, step53068⟩, step53069⟩, True.intro⟩
  decide +kernel

theorem step23751 : Forces 13 101 9 [1,2,0,0,0,6,5,8,7,0,0,4] [] Required := by
  refine priced 10002 [(250,p 0x659314918a40b51c528c4d13c618830c2),(438,p 0x659314916a40a51c528c4cd24418820c2),(187,p 0xcb262923cd24418820c2),(500,p 0xcae52923cb24418820c2)] ?_
  decide +kernel

theorem step53070 : Forces 13 101 10 [1,2,0,0,0,6,5,0,7,8,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step53071 : Forces 13 101 10 [1,2,9,0,0,6,5,0,7,8,0,4] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step53072 : Forces 13 101 10 [1,2,0,9,0,6,5,0,7,8,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step53073 : Forces 13 101 10 [1,2,0,0,9,6,5,0,7,8,0,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step53074 : Forces 13 101 10 [1,2,0,0,0,6,5,9,7,8,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step53075 : Forces 13 101 10 [1,2,0,0,0,6,5,0,7,8,9,4] [] Required := by
  refine priced 10000 [(667,p 0x54941c420c3cf24418820c2),(666,p 0x54941c420c3cd24418820c2),(667,p 0x26420e3cb1c318818c2)] ?_
  decide +kernel

theorem step23752 : Forces 13 101 9 [1,2,0,0,0,6,5,0,7,8,0,4] [] Required := by
  refine splitGap ?_ step53070 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53071⟩, step53072⟩, step53073⟩, True.intro⟩, True.intro⟩, step53074⟩, True.intro⟩, True.intro⟩, step53075⟩, True.intro⟩
  decide +kernel

theorem step53076 : Forces 13 101 10 [1,2,0,0,0,6,5,0,7,0,8,4] [9] Required := by
  refine priced 18 [(1,p 0x32629264941c4a0c44f2c518828c2),(1,p 0x3262924c941c420c3cd24418820c2),(1,p 0x314a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step53077 : Forces 13 101 10 [1,2,9,0,0,6,5,0,7,0,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step53078 : Forces 13 101 10 [1,2,0,9,0,6,5,0,7,0,8,4] [] Required := by
  refine priced 7 [(1,p 0x1931492a4a0e25061e39482c418820c2)] ?_
  decide +kernel

theorem step104090 : Forces 13 101 11 [1,2,0,0,9,6,5,0,7,0,8,4] [10] Required := by
  refine priced 18 [(1,p 0x193149324a0e250610828f2c518828c2),(1,p 0xc98a493250710830d24418820c2),(1,p 0xc528990838b1c318818c2)] ?_
  decide +kernel

theorem step104091 : Forces 13 101 11 [1,2,10,0,9,6,5,0,7,0,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step104092 : Forces 13 101 11 [1,2,0,10,9,6,5,0,7,0,8,4] [] Required := by
  refine priced 33 [(1,p 0xc98a49931071483094144a083c718838c2),(2,p 0x64c524a928389418420a2c518828c2),(6,p 0x5294)] ?_
  decide +kernel

theorem step104093 : Forces 13 101 11 [1,2,0,0,9,6,5,10,7,0,8,4] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step350608 : Forces 13 101 14 [1,2,0,0,9,6,5,0,7,10,8,4] [13] Required := by
  refine priced 18 [(1,p 0x324a0e250610828f2c518828c2),(1,p 0x13250710830d24418820c2),(1,p 0x990838b1c318818c2)] ?_
  decide +kernel

theorem step350609 : Forces 13 101 14 [1,2,13,0,9,6,5,0,7,10,8,4] [] Required := by
  refine collision 1 3 4 6 15 ?_
  decide +kernel

theorem step350610 : Forces 13 101 14 [1,2,0,13,9,6,5,0,7,10,8,4] [] Required := by
  refine collision 3 5 9 12 22 ?_
  decide +kernel

theorem step350611 : Forces 13 101 14 [1,2,0,0,9,6,5,13,7,10,8,4] [] Required := by
  refine collision 6 8 9 11 18 ?_
  decide +kernel

theorem step257384 : Forces 13 101 13 [1,2,0,0,9,6,5,0,7,10,8,4] [] Required := by
  refine splitGap ?_ step350608 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350609⟩, step350610⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350611⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169704 : Forces 13 101 12 [1,2,0,0,9,6,5,0,7,10,8,4] [] Required := by
  refine advance 10 12 ?_ step257384
  decide +kernel

theorem step104094 : Forces 13 101 11 [1,2,0,0,9,6,5,0,7,10,8,4] [] Required := by
  refine advance 5 7 ?_ step169704
  decide +kernel

theorem step53079 : Forces 13 101 10 [1,2,0,0,9,6,5,0,7,0,8,4] [] Required := by
  refine splitGap ?_ step104090 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104091⟩, step104092⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104093⟩, True.intro⟩, step104094⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53080 : Forces 13 101 10 [1,2,0,0,0,6,5,9,7,0,8,4] [] Required := by
  refine priced 9998 [(80,p 0x19314918a40b51c528c4d33c718838c2),(1205,p 0x64c524529044d24418820c2),(201,p 0x2e52923cd24418820c2),(120,p 0x3491c318818c2)] ?_
  decide +kernel

theorem step104095 : Forces 13 101 11 [1,2,0,0,0,6,5,0,7,9,8,4] [10] Required := by
  refine priced 18 [(1,p 0x64941c4a0c44f2c518828c2),(1,p 0x4c941c420c3cd24418820c2),(1,p 0x26420e34b1c318818c2)] ?_
  decide +kernel

theorem step104096 : Forces 13 101 11 [1,2,10,0,0,6,5,0,7,9,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step104097 : Forces 13 101 11 [1,2,0,10,0,6,5,0,7,9,8,4] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step104098 : Forces 13 101 11 [1,2,0,0,10,6,5,0,7,9,8,4] [] Required := by
  refine collision 4 7 9 12 21 ?_
  decide +kernel

theorem step104099 : Forces 13 101 11 [1,2,0,0,0,6,5,10,7,9,8,4] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step53081 : Forces 13 101 10 [1,2,0,0,0,6,5,0,7,9,8,4] [] Required := by
  refine splitGap ?_ step104095 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104096⟩, step104097⟩, step104098⟩, True.intro⟩, True.intro⟩, step104099⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23753 : Forces 13 101 9 [1,2,0,0,0,6,5,0,7,0,8,4] [] Required := by
  refine splitGap ?_ step53076 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53077⟩, step53078⟩, step53079⟩, True.intro⟩, True.intro⟩, step53080⟩, True.intro⟩, step53081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10850 : Forces 13 101 8 [1,2,0,0,0,6,5,0,7,0,0,4] [] Required := by
  refine splitGap ?_ step23747 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23748⟩, step23749⟩, step23750⟩, True.intro⟩, True.intro⟩, step23751⟩, True.intro⟩, step23752⟩, step23753⟩, True.intro⟩
  decide +kernel

theorem step23754 : Forces 13 101 9 [1,2,0,0,0,6,5,0,0,7,0,4] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step23755 : Forces 13 101 9 [1,2,8,0,0,6,5,0,0,7,0,4] [] Required := by
  refine collision 0 3 5 7 11 ?_
  decide +kernel

theorem step53082 : Forces 13 101 10 [1,2,0,8,0,6,5,0,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step53083 : Forces 13 101 10 [1,2,9,8,0,6,5,0,0,7,0,4] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step53084 : Forces 13 101 10 [1,2,0,8,9,6,5,0,0,7,0,4] [] Required := by
  refine priced 10002 [(139,p 0x3262d46592d07148309414420834618830c2),(417,p 0x3262d46572907128308414420834618830c2),(555,p 0xc98b51954941c420c24418820c2)] ?_
  decide +kernel

theorem step53085 : Forces 13 101 10 [1,2,0,8,0,6,5,9,0,7,0,4] [] Required := by
  refine priced 10002 [(556,p 0x3262d464a4a0524e252622394824418820c2),(277,p 0x19316a2e5250252722394824418820c2),(834,p 0x19316a2a4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step53086 : Forces 13 101 10 [1,2,0,8,0,6,5,0,9,7,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step104100 : Forces 13 101 11 [1,2,0,8,0,6,5,0,0,7,9,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step104101 : Forces 13 101 11 [1,2,10,8,0,6,5,0,0,7,9,4] [] Required := by
  refine collision 0 3 10 12 13 ?_
  decide +kernel

theorem step104102 : Forces 13 101 11 [1,2,0,8,10,6,5,0,0,7,9,4] [] Required := by
  refine collision 4 6 9 11 16 ?_
  decide +kernel

theorem step257385 : Forces 13 101 13 [1,2,0,8,0,6,5,10,0,7,9,4] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step257386 : Forces 13 101 13 [1,2,12,8,0,6,5,10,0,7,9,4] [] Required := by
  refine collision 2 4 9 12 20 ?_
  decide +kernel

theorem step257387 : Forces 13 101 13 [1,2,0,8,12,6,5,10,0,7,9,4] [] Required := by
  refine collision 3 5 9 12 20 ?_
  decide +kernel

theorem step257388 : Forces 13 101 13 [1,2,0,8,0,6,5,10,12,7,9,4] [] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step169705 : Forces 13 101 12 [1,2,0,8,0,6,5,10,0,7,9,4] [] Required := by
  refine splitGap ?_ step257385 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step257386⟩, True.intro⟩, step257387⟩, True.intro⟩, True.intro⟩, True.intro⟩, step257388⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step104103 : Forces 13 101 11 [1,2,0,8,0,6,5,10,0,7,9,4] [] Required := by
  refine advance 5 7 ?_ step169705
  decide +kernel

theorem step104104 : Forces 13 101 11 [1,2,0,8,0,6,5,0,10,7,9,4] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step53087 : Forces 13 101 10 [1,2,0,8,0,6,5,0,0,7,9,4] [] Required := by
  refine splitGap ?_ step104100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104101⟩, True.intro⟩, step104102⟩, True.intro⟩, True.intro⟩, step104103⟩, step104104⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step23756 : Forces 13 101 9 [1,2,0,8,0,6,5,0,0,7,0,4] [] Required := by
  refine splitGap ?_ step53082 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53083⟩, True.intro⟩, step53084⟩, True.intro⟩, True.intro⟩, step53085⟩, step53086⟩, True.intro⟩, step53087⟩, True.intro⟩
  decide +kernel

theorem step23757 : Forces 13 101 9 [1,2,0,0,8,6,5,0,0,7,0,4] [] Required := by
  refine priced 9999 [(370,p 0x64c5a8cb2620e29061482913c718838c2),(371,p 0x19316a2e990838d1c318818c2),(370,p 0x19316a2a990838d1c318818c2),(741,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step53088 : Forces 13 101 10 [1,2,0,0,0,6,5,8,0,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step53089 : Forces 13 101 10 [1,2,9,0,0,6,5,8,0,7,0,4] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step53090 : Forces 13 101 10 [1,2,0,9,0,6,5,8,0,7,0,4] [] Required := by
  refine priced 10002 [(556,p 0x3262d464a4a0524e252622394824418820c2),(277,p 0x19316a2e5250252722394824418820c2),(834,p 0x19316a2a4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step53091 : Forces 13 101 10 [1,2,0,0,9,6,5,8,0,7,0,4] [] Required := by
  refine priced 9998 [(333,p 0x3262d464c4a0624e29261492913c718838c2),(1000,p 0x64c5a8a92940d1c318818c2),(334,p 0x64c5a8a92940b1c318818c2),(333,p 0x64c5a8992940b1c318818c2)] ?_
  decide +kernel

theorem step53092 : Forces 13 101 10 [1,2,0,0,0,6,5,8,9,7,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step53093 : Forces 13 101 10 [1,2,0,0,0,6,5,8,0,7,9,4] [] Required := by
  refine collision 6 8 10 12 13 ?_
  decide +kernel

theorem step23758 : Forces 13 101 9 [1,2,0,0,0,6,5,8,0,7,0,4] [] Required := by
  refine splitGap ?_ step53088 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53089⟩, step53090⟩, step53091⟩, True.intro⟩, True.intro⟩, True.intro⟩, step53092⟩, True.intro⟩, step53093⟩, True.intro⟩
  decide +kernel

theorem step53094 : Forces 13 101 10 [1,2,0,0,0,6,5,0,8,7,0,4] [9] Required := by
  refine priced 18 [(1,p 0x64c5a862d264941c4a0c44f2c518828c2),(1,p 0x64c5a862d24c941c420c3cd24418820c2),(1,p 0x19316a26420e34b1c318818c2)] ?_
  decide +kernel

theorem step53095 : Forces 13 101 10 [1,2,9,0,0,6,5,0,8,7,0,4] [] Required := by
  refine collision 1 3 5 7 11 ?_
  decide +kernel

theorem step53096 : Forces 13 101 10 [1,2,0,9,0,6,5,0,8,7,0,4] [] Required := by
  refine priced 6 [(1,p 0x3262d431692a4a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step53097 : Forces 13 101 10 [1,2,0,0,9,6,5,0,8,7,0,4] [] Required := by
  refine collision 4 6 8 10 15 ?_
  decide +kernel

theorem step53098 : Forces 13 101 10 [1,2,0,0,0,6,5,9,8,7,0,4] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step53099 : Forces 13 101 10 [1,2,0,0,0,6,5,0,8,7,9,4] [] Required := by
  refine priced 10000 [(667,p 0x54941c420c3cf24418820c2),(666,p 0x54941c420c3cd24418820c2),(667,p 0x26420e3cb1c318818c2)] ?_
  decide +kernel

theorem step23759 : Forces 13 101 9 [1,2,0,0,0,6,5,0,8,7,0,4] [] Required := by
  refine splitGap ?_ step53094 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53095⟩, step53096⟩, step53097⟩, True.intro⟩, True.intro⟩, step53098⟩, True.intro⟩, True.intro⟩, step53099⟩, True.intro⟩
  decide +kernel

theorem step53100 : Forces 13 101 10 [1,2,0,0,0,6,5,0,0,7,8,4] [9] Required := by
  refine priced 18 [(1,p 0x1964941c4a0c44f2c518828c2),(1,p 0x194c941c420c3cd24418820c2),(1,p 0x9a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step53101 : Forces 13 101 10 [1,2,9,0,0,6,5,0,0,7,8,4] [] Required := by
  refine collision 0 3 10 12 12 ?_
  decide +kernel

theorem step104105 : Forces 13 101 11 [1,2,0,9,0,6,5,0,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xcb24a0e25062239482c518828c2),(1,p 0xca64a0e21061e314824418820c2),(1,p 0x4d321071a29481c318818c2)] ?_
  decide +kernel

theorem step104106 : Forces 13 101 11 [1,2,10,9,0,6,5,0,0,7,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step104107 : Forces 13 101 11 [1,2,0,9,10,6,5,0,0,7,8,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step104108 : Forces 13 101 11 [1,2,0,9,0,6,5,10,0,7,8,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step104109 : Forces 13 101 11 [1,2,0,9,0,6,5,0,10,7,8,4] [] Required := by
  refine priced 10002 [(833,p 0x2a4a0e25061e394824418820c2),(834,p 0x264a0e21061e394824418820c2)] ?_
  decide +kernel

theorem step53102 : Forces 13 101 10 [1,2,0,9,0,6,5,0,0,7,8,4] [] Required := by
  refine splitGap ?_ step104105 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104106⟩, True.intro⟩, step104107⟩, True.intro⟩, True.intro⟩, step104108⟩, step104109⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53103 : Forces 13 101 10 [1,2,0,0,9,6,5,0,0,7,8,4] [] Required := by
  refine collision 4 6 9 11 15 ?_
  decide +kernel

theorem step104110 : Forces 13 101 11 [1,2,0,0,0,6,5,9,0,7,8,4] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c44f2c518828c2),(1,p 0x6494a04a4e3cd24418820c2),(1,p 0x264a5034b1c318818c2)] ?_
  decide +kernel

theorem step104111 : Forces 13 101 11 [1,2,10,0,0,6,5,9,0,7,8,4] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step350612 : Forces 13 101 14 [1,2,0,10,0,6,5,9,0,7,8,4] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step350613 : Forces 13 101 14 [1,2,13,10,0,6,5,9,0,7,8,4] [] Required := by
  refine collision 1 3 9 11 15 ?_
  decide +kernel

theorem step350614 : Forces 13 101 14 [1,2,0,10,13,6,5,9,0,7,8,4] [] Required := by
  refine collision 4 6 9 12 19 ?_
  decide +kernel

theorem step350615 : Forces 13 101 14 [1,2,0,10,0,6,5,9,13,7,8,4] [] Required := by
  refine collision 5 8 8 10 20 ?_
  decide +kernel

theorem step257389 : Forces 13 101 13 [1,2,0,10,0,6,5,9,0,7,8,4] [] Required := by
  refine splitGap ?_ step350612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step350613⟩, True.intro⟩, step350614⟩, True.intro⟩, True.intro⟩, True.intro⟩, step350615⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step169706 : Forces 13 101 12 [1,2,0,10,0,6,5,9,0,7,8,4] [] Required := by
  refine advance 10 12 ?_ step257389
  decide +kernel

theorem step104112 : Forces 13 101 11 [1,2,0,10,0,6,5,9,0,7,8,4] [] Required := by
  refine advance 5 7 ?_ step169706
  decide +kernel

theorem step104113 : Forces 13 101 11 [1,2,0,0,10,6,5,9,0,7,8,4] [] Required := by
  refine priced 10001 [(1667,p 0xb92940b1c318818c2),(1666,p 0x12948b1c318818c2),(1667,p 0x94a42108)] ?_
  decide +kernel

theorem step104114 : Forces 13 101 11 [1,2,0,0,0,6,5,9,10,7,8,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step53104 : Forces 13 101 10 [1,2,0,0,0,6,5,9,0,7,8,4] [] Required := by
  refine splitGap ?_ step104110 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step104111⟩, step104112⟩, step104113⟩, True.intro⟩, True.intro⟩, True.intro⟩, step104114⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step53105 : Forces 13 101 10 [1,2,0,0,0,6,5,0,9,7,8,4] [] Required := by
  refine priced 10000 [(667,p 0x54941c420c3cf24418820c2),(666,p 0x54941c420c3cd24418820c2),(667,p 0x26420e3cb1c318818c2)] ?_
  decide +kernel

theorem step23760 : Forces 13 101 9 [1,2,0,0,0,6,5,0,0,7,8,4] [] Required := by
  refine splitGap ?_ step53100 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step53101⟩, step53102⟩, step53103⟩, True.intro⟩, True.intro⟩, step53104⟩, step53105⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step10851 : Forces 13 101 8 [1,2,0,0,0,6,5,0,0,7,0,4] [] Required := by
  refine splitGap ?_ step23754 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step23755⟩, step23756⟩, step23757⟩, True.intro⟩, True.intro⟩, step23758⟩, step23759⟩, True.intro⟩, step23760⟩, True.intro⟩
  decide +kernel

theorem step10852 : Forces 13 101 8 [1,2,0,0,0,6,5,0,0,0,7,4] [] Required := by
  refine collision 5 7 10 12 11 ?_
  decide +kernel

theorem step4324 : Forces 13 101 7 [1,2,0,0,0,6,5,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step10845 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step10846⟩, step10847⟩, step10848⟩, True.intro⟩, True.intro⟩, step10849⟩, step10850⟩, step10851⟩, step10852⟩, True.intro⟩
  decide +kernel

end Pure13L101
