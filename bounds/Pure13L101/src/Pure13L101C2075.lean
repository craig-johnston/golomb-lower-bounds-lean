import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20881 : Forces 13 101 8 [4,1,0,0,0,0,6,0,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32c92839344f2c518828c2),(1,p 0x19316a3299283913cd24418820c2),(1,p 0x19316a26990838f34b1c318818c2)] ?_
  decide +kernel

theorem step20882 : Forces 13 101 8 [4,1,7,0,0,0,6,0,0,3,0,2] [] Required := by
  refine priced 10001 [(667,p 0xc98b51954a41c8a268a41852082902),(333,p 0xc98b51954941c89e58841842082102),(333,p 0xc98b5154c841c89e58841842082102),(667,p 0xc98b51544841c79a2108)] ?_
  decide +kernel

theorem step47835 : Forces 13 101 9 [4,1,0,7,0,0,6,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c9a239482c518828c2),(1,p 0xc98b5194c941c89e314824418820c2),(1,p 0xc98b5134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step47836 : Forces 13 101 9 [4,1,8,7,0,0,6,0,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb25a0e55320a41051862883142),(104,p 0x64c5a8cb25a0e5531ca40e51862883142),(48,p 0x64c5a8cb25a0e5511ca40e51862883142),(19,p 0x64c5a8cb25a0e4511ca40e51852882942),(200,p 0x64c5a8cb25a0e45118a40c51852882942),(200,p 0x64c5a8cb2520e45118a40c51852882942),(19,p 0x64c5a8cae520e45118a40c51852882942),(19,p 0x64c5a8cae420e44f18a40a51852882942),(57,p 0x19316a32b9083913c52902946),(38,p 0x19316a32a9083913c52902946),(19,p 0x19316a2aa9083913452902946),(915,p 0x3262d455121071e314a)] ?_
  decide +kernel

theorem step47837 : Forces 13 101 9 [4,1,0,7,8,0,6,0,0,3,0,2] [] Required := by
  refine priced 11 [(1,p 0x64c5a8cae520e44831439882c518828c2),(1,p 0x19316a2a890838f18c50e18c4)] ?_
  decide +kernel

theorem step97883 : Forces 13 101 10 [4,1,0,7,0,8,6,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step97884 : Forces 13 101 10 [4,1,9,7,0,8,6,0,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step97885 : Forces 13 101 10 [4,1,0,7,9,8,6,0,0,3,0,2] [] Required := by
  refine priced 9998 [(333,p 0x3262d4659310714830a41442083c718838c2),(334,p 0xc98b51954941c420c24418820c2),(666,p 0x64c5a8aa2420e1c318818c2),(500,p 0x3262d455121070e18c4)] ?_
  decide +kernel

theorem step163846 : Forces 13 101 11 [4,1,0,7,0,8,6,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step163847 : Forces 13 101 11 [4,1,10,7,0,8,6,9,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step163848 : Forces 13 101 11 [4,1,0,7,10,8,6,9,0,3,0,2] [] Required := by
  refine priced 10000 [(278,p 0x64c5a8c98940a49c524c2c518828c2),(833,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step163849 : Forces 13 101 11 [4,1,0,7,0,8,6,9,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step163850 : Forces 13 101 11 [4,1,0,7,0,8,6,9,0,3,10,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step97886 : Forces 13 101 10 [4,1,0,7,0,8,6,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step163846 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163847⟩, True.intro⟩, step163848⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163849⟩, True.intro⟩, step163850⟩, True.intro⟩
  decide +kernel

theorem step97887 : Forces 13 101 10 [4,1,0,7,0,8,6,0,9,3,0,2] [] Required := by
  refine priced 10005 [(152,p 0x3262d4316932620e2d062a49483c718838c2),(227,p 0x3262d431692a520e25061e394824418820c2),(1060,p 0x3262d43169264a0e21061e314824418820c2),(303,p 0xc5ac294a)] ?_
  decide +kernel

theorem step97888 : Forces 13 101 10 [4,1,0,7,0,8,6,0,0,3,9,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step47838 : Forces 13 101 9 [4,1,0,7,0,8,6,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step97883 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97884⟩, True.intro⟩, step97885⟩, True.intro⟩, True.intro⟩, step97886⟩, step97887⟩, True.intro⟩, step97888⟩, True.intro⟩
  decide +kernel

theorem step97889 : Forces 13 101 10 [4,1,0,7,0,0,6,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step97890 : Forces 13 101 10 [4,1,9,7,0,0,6,8,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step97891 : Forces 13 101 10 [4,1,0,7,9,0,6,8,0,3,0,2] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2),(2222,p 0x5ad6)] ?_
  decide +kernel

theorem step163851 : Forces 13 101 11 [4,1,0,7,0,9,6,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step163852 : Forces 13 101 11 [4,1,10,7,0,9,6,8,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step163853 : Forces 13 101 11 [4,1,0,7,10,9,6,8,0,3,0,2] [] Required := by
  refine priced 10000 [(278,p 0x64c5a8c98940a49c524c2c518828c2),(833,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step163854 : Forces 13 101 11 [4,1,0,7,0,9,6,8,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step163855 : Forces 13 101 11 [4,1,0,7,0,9,6,8,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step97892 : Forces 13 101 10 [4,1,0,7,0,9,6,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step163851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163852⟩, True.intro⟩, step163853⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163854⟩, True.intro⟩, step163855⟩, True.intro⟩
  decide +kernel

theorem step97893 : Forces 13 101 10 [4,1,0,7,0,0,6,8,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step97894 : Forces 13 101 10 [4,1,0,7,0,0,6,8,0,3,9,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step47839 : Forces 13 101 9 [4,1,0,7,0,0,6,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step97889 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97890⟩, True.intro⟩, step97891⟩, step97892⟩, True.intro⟩, True.intro⟩, step97893⟩, True.intro⟩, step97894⟩, True.intro⟩
  decide +kernel

theorem step47840 : Forces 13 101 9 [4,1,0,7,0,0,6,0,8,3,0,2] [] Required := by
  refine priced 9999 [(345,p 0x64c5a862d264a41c99e39482c518828c2),(345,p 0x64c5a862d254a41c89e39482c518820c2),(689,p 0x64c5a862d254941c89e394824418820c2)] ?_
  decide +kernel

theorem step97895 : Forces 13 101 10 [4,1,0,7,0,0,6,0,0,3,8,2] [9] Required := by
  refine priced 18 [(1,p 0x1964941c9a239482c518828c2),(1,p 0x194c941c89e314824418820c2),(1,p 0x134c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step97896 : Forces 13 101 10 [4,1,9,7,0,0,6,0,0,3,8,2] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step97897 : Forces 13 101 10 [4,1,0,7,9,0,6,0,0,3,8,2] [] Required := by
  refine priced 10002 [(667,p 0xcb2520e44831439882c518828c2),(333,p 0xcaa420e44731439882c518820c2),(667,p 0x2a890838f18c50e18c4),(333,p 0x8420318c)] ?_
  decide +kernel

theorem step97898 : Forces 13 101 10 [4,1,0,7,0,9,6,0,0,3,8,2] [] Required := by
  refine priced 10002 [(833,p 0xcaa4a0e21061e314824418820c2),(834,p 0xca6420e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step347724 : Forces 13 101 13 [4,1,0,7,0,0,6,9,0,3,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step347725 : Forces 13 101 13 [4,1,12,7,0,0,6,9,0,3,8,2] [] Required := by
  refine collision 1 3 9 12 13 ?_
  decide +kernel

theorem step347726 : Forces 13 101 13 [4,1,0,7,12,0,6,9,0,3,8,2] [] Required := by
  refine priced 9998 [(937,p 0x64c4a0524e44831439882c518828c2),(313,p 0xa4a4398c24418818c2),(1875,p 0x318c)] ?_
  decide +kernel

theorem step347727 : Forces 13 101 13 [4,1,0,7,0,12,6,9,0,3,8,2] [] Required := by
  refine priced 9999 [(1304,p 0x32525025271e314824418820c2),(435,p 0x292916294824418818c2),(2609,p 0x294a)] ?_
  decide +kernel

theorem step347728 : Forces 13 101 13 [4,1,0,7,0,0,6,9,12,3,8,2] [] Required := by
  refine collision 6 8 8 10 15 ?_
  decide +kernel

theorem step250871 : Forces 13 101 12 [4,1,0,7,0,0,6,9,0,3,8,2] [] Required := by
  refine splitGap ?_ step347724 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step347725⟩, True.intro⟩, step347726⟩, step347727⟩, True.intro⟩, True.intro⟩, step347728⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step163856 : Forces 13 101 11 [4,1,0,7,0,0,6,9,0,3,8,2] [] Required := by
  refine advance 9 11 ?_ step250871
  decide +kernel

theorem step97899 : Forces 13 101 10 [4,1,0,7,0,0,6,9,0,3,8,2] [] Required := by
  refine advance 10 12 ?_ step163856
  decide +kernel

theorem step97900 : Forces 13 101 10 [4,1,0,7,0,0,6,0,9,3,8,2] [] Required := by
  refine priced 10001 [(238,p 0x64c41c9a239482c518828c2),(238,p 0x4c941c89e294824418818c2),(1191,p 0x4c941c79e294824418818c2),(238,p 0x4c941c79e29481c318818c2),(952,p 0x1a294a)] ?_
  decide +kernel

theorem step47841 : Forces 13 101 9 [4,1,0,7,0,0,6,0,0,3,8,2] [] Required := by
  refine splitGap ?_ step97895 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97896⟩, True.intro⟩, step97897⟩, step97898⟩, True.intro⟩, step97899⟩, step97900⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step20883 : Forces 13 101 8 [4,1,0,7,0,0,6,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step47835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47836⟩, True.intro⟩, step47837⟩, step47838⟩, True.intro⟩, step47839⟩, step47840⟩, True.intro⟩, step47841⟩, True.intro⟩
  decide +kernel

theorem step20884 : Forces 13 101 8 [4,1,0,0,7,0,6,0,0,3,0,2] [] Required := by
  refine priced 10002 [(278,p 0xc98b51964a41c990628f2c518828c2),(278,p 0xc98b51964a41c890628f2c518828c2),(277,p 0xc98b51954a41c890628f2c518820c2),(139,p 0xc98b51544841c78e628b1c318818c2),(695,p 0xc98b51544841c78c628b1c318818c2),(139,p 0x64c5a8aa2420e3c631458e18c4)] ?_
  decide +kernel

theorem step47842 : Forces 13 101 9 [4,1,0,0,0,7,6,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step47843 : Forces 13 101 9 [4,1,8,0,0,7,6,0,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step97901 : Forces 13 101 10 [4,1,0,8,0,7,6,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step97902 : Forces 13 101 10 [4,1,9,8,0,7,6,0,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d46592d0714831320a41051862883142),(104,p 0x3262d46592d071483131ca40e51862883142),(48,p 0x3262d46592d071483111ca40e51862883142),(19,p 0x3262d46592d071083111ca40e51852882942),(200,p 0x3262d46592d0710831118a40c51852882942),(200,p 0x3262d4659290710831118a40c51852882942),(19,p 0x3262d4657290710831118a40c51852882942),(19,p 0x3262d4657210710830f18a40a51852882942),(57,p 0xc98b5195c841c420c3c52902946),(38,p 0xc98b51954841c420c3c52902946),(19,p 0xc98b51554841c420c3452902946),(915,p 0xc98b51544841c314a)] ?_
  decide +kernel

theorem step97903 : Forces 13 101 10 [4,1,0,8,9,7,6,0,0,3,0,2] [] Required := by
  refine priced 9998 [(333,p 0x3262d4659310714830a41442083c718838c2),(334,p 0xc98b51954941c420c24418820c2),(666,p 0x64c5a8aa2420e1c318818c2),(500,p 0x3262d455121070e18c4)] ?_
  decide +kernel

theorem step163857 : Forces 13 101 11 [4,1,0,8,0,7,6,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step163858 : Forces 13 101 11 [4,1,10,8,0,7,6,9,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step163859 : Forces 13 101 11 [4,1,0,8,10,7,6,9,0,3,0,2] [] Required := by
  refine priced 10000 [(278,p 0x64c5a8c98940a49c524c2c518828c2),(833,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step163860 : Forces 13 101 11 [4,1,0,8,0,7,6,9,10,3,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step163861 : Forces 13 101 11 [4,1,0,8,0,7,6,9,0,3,10,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step97904 : Forces 13 101 10 [4,1,0,8,0,7,6,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step163857 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163858⟩, True.intro⟩, step163859⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163860⟩, True.intro⟩, step163861⟩, True.intro⟩
  decide +kernel

theorem step97905 : Forces 13 101 10 [4,1,0,8,0,7,6,0,9,3,0,2] [] Required := by
  refine priced 10005 [(152,p 0x3262d4316932620e2d062a49483c718838c2),(227,p 0x3262d431692a520e25061e394824418820c2),(1060,p 0x3262d43169264a0e21061e314824418820c2),(303,p 0xc5ac294a)] ?_
  decide +kernel

theorem step97906 : Forces 13 101 10 [4,1,0,8,0,7,6,0,0,3,9,2] [] Required := by
  refine priced 10002 [(1667,p 0xcaa420e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step47844 : Forces 13 101 9 [4,1,0,8,0,7,6,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step97901 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97902⟩, True.intro⟩, step97903⟩, True.intro⟩, True.intro⟩, step97904⟩, step97905⟩, True.intro⟩, step97906⟩, True.intro⟩
  decide +kernel

theorem step47845 : Forces 13 101 9 [4,1,0,0,8,7,6,0,0,3,0,2] [] Required := by
  refine priced 9998 [(256,p 0x64c5a8cb2620e2d061482913c718838c2),(257,p 0x64c5a8caa4a0e210610828f24418820c2),(256,p 0x3262d4655250710830f24418820c2),(1026,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step47846 : Forces 13 101 9 [4,1,0,0,0,7,6,8,0,3,0,2] [] Required := by
  refine priced 10000 [(741,p 0x3262d464a4a0524e44f24418820c2),(185,p 0x3262d464a4a04a4e3cd24418820c2),(555,p 0x19316a2a4a503cb24418818c2),(556,p 0x64c5a8525234b1c318818c2)] ?_
  decide +kernel

theorem step47847 : Forces 13 101 9 [4,1,0,0,0,7,6,0,8,3,0,2] [] Required := by
  refine priced 10002 [(98,p 0x64c5a862d264c41c620c5513c718830c2),(392,p 0x64c5a862d254a41c420c3cd24418820c2),(686,p 0x64c5a862d24c941c420c3cd24418820c2),(393,p 0x64c5a862d24c941c420c3cd24418818c2)] ?_
  decide +kernel

theorem step47848 : Forces 13 101 9 [4,1,0,0,0,7,6,0,0,3,8,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step20885 : Forces 13 101 8 [4,1,0,0,0,7,6,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step47842 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47843⟩, step47844⟩, step47845⟩, True.intro⟩, True.intro⟩, step47846⟩, step47847⟩, True.intro⟩, step47848⟩, True.intro⟩
  decide +kernel

theorem step47849 : Forces 13 101 9 [4,1,0,0,0,0,6,7,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b519312812939344f2c518828c2),(1,p 0xc98b51925281293913cd24418820c2),(1,p 0x64c5a8992940f34b1c318818c2)] ?_
  decide +kernel

theorem step47850 : Forces 13 101 9 [4,1,8,0,0,0,6,7,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 13 ?_
  decide +kernel

theorem step97907 : Forces 13 101 10 [4,1,0,8,0,0,6,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step97908 : Forces 13 101 10 [4,1,9,8,0,0,6,7,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d464c4a05a4e55320a41051862883142),(104,p 0x3262d464c4a05a4e5531ca40e51862883142),(48,p 0x3262d464c4a05a4e5511ca40e51862883142),(19,p 0x3262d464c4a05a4e4511ca40e51852882942),(200,p 0x3262d464c4a05a4e45118a40c51852882942),(200,p 0x3262d464c4a0524e45118a40c51852882942),(19,p 0x3262d464b4a0524e45118a40c51852882942),(19,p 0x19316a325a5044f18a40a51852882942),(57,p 0x64c5a8c9694113c52902946),(38,p 0x64c5a8c9494113c52902946),(19,p 0x64c5a8a9494113452902946),(915,p 0x3262d429291e314a)] ?_
  decide +kernel

theorem step97909 : Forces 13 101 10 [4,1,0,8,9,0,6,7,0,3,0,2] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2),(2222,p 0x5ad6)] ?_
  decide +kernel

theorem step163862 : Forces 13 101 11 [4,1,0,8,0,9,6,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step163863 : Forces 13 101 11 [4,1,10,8,0,9,6,7,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step163864 : Forces 13 101 11 [4,1,0,8,10,9,6,7,0,3,0,2] [] Required := by
  refine priced 10000 [(278,p 0x64c5a8c98940a49c524c2c518828c2),(833,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step163865 : Forces 13 101 11 [4,1,0,8,0,9,6,7,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step163866 : Forces 13 101 11 [4,1,0,8,0,9,6,7,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step97910 : Forces 13 101 10 [4,1,0,8,0,9,6,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step163862 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163863⟩, True.intro⟩, step163864⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163865⟩, True.intro⟩, step163866⟩, True.intro⟩
  decide +kernel

theorem step97911 : Forces 13 101 10 [4,1,0,8,0,0,6,7,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step163867 : Forces 13 101 11 [4,1,0,8,0,0,6,7,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step163868 : Forces 13 101 11 [4,1,10,8,0,0,6,7,0,3,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step163869 : Forces 13 101 11 [4,1,0,8,10,0,6,7,0,3,9,2] [] Required := by
  refine priced 10002 [(385,p 0x64c4a0524e44831439882c518828c2),(384,p 0x64a4a0524e44831439882c518828c2),(385,p 0x64a4a0524e44831439882c518820c2),(769,p 0x318c)] ?_
  decide +kernel

theorem step163870 : Forces 13 101 11 [4,1,0,8,0,10,6,7,0,3,9,2] [] Required := by
  refine priced 10 [(1,p 0x32525029271e314824418820c2),(2,p 0x4a5214a50e18c4),(3,p 0x294a)] ?_
  decide +kernel

theorem step163871 : Forces 13 101 11 [4,1,0,8,0,0,6,7,10,3,9,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step97912 : Forces 13 101 10 [4,1,0,8,0,0,6,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step163867 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163868⟩, True.intro⟩, step163869⟩, step163870⟩, True.intro⟩, True.intro⟩, step163871⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47851 : Forces 13 101 9 [4,1,0,8,0,0,6,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step97907 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97908⟩, True.intro⟩, step97909⟩, step97910⟩, True.intro⟩, True.intro⟩, step97911⟩, True.intro⟩, step97912⟩, True.intro⟩
  decide +kernel

theorem step97913 : Forces 13 101 10 [4,1,0,0,8,0,6,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c990628f2c518828c2),(1,p 0x64c5a8c92940949c88e628d24418820c2),(1,p 0x3262d44c94a078c628b1c318818c2)] ?_
  decide +kernel

theorem step97914 : Forces 13 101 10 [4,1,9,0,8,0,6,7,0,3,0,2] [] Required := by
  refine priced 10002 [(227,p 0x3262d464a4a0524e44831468a41852082902),(228,p 0x3262d464a4a0524e44831458a41852082102),(1136,p 0x3262d454a4a04a4e44731458841842082102),(682,p 0x19316a1294873182108)] ?_
  decide +kernel

theorem step97915 : Forces 13 101 10 [4,1,0,9,8,0,6,7,0,3,0,2] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2),(2222,p 0x5ad6)] ?_
  decide +kernel

theorem step97916 : Forces 13 101 10 [4,1,0,0,8,9,6,7,0,3,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step97917 : Forces 13 101 10 [4,1,0,0,8,0,6,7,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a0990628f2c518828c2),(1,p 0xc98b50c5a488e628d24418820c2),(1,p 0x64c5a878c628b1c318818c2)] ?_
  decide +kernel

theorem step97918 : Forces 13 101 10 [4,1,0,0,8,0,6,7,0,3,9,2] [] Required := by
  refine priced 9999 [(119,p 0xc98940c49ca9062912c518828c2),(595,p 0xc98940a49c890628f2c518828c2),(1191,p 0xa4a478c628b1c318818c2),(357,p 0x63182108)] ?_
  decide +kernel

theorem step47852 : Forces 13 101 9 [4,1,0,0,8,0,6,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step97913 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97914⟩, step97915⟩, True.intro⟩, step97916⟩, True.intro⟩, True.intro⟩, step97917⟩, True.intro⟩, step97918⟩, True.intro⟩
  decide +kernel

theorem step97919 : Forces 13 101 10 [4,1,0,0,0,8,6,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step97920 : Forces 13 101 10 [4,1,9,0,0,8,6,7,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step163872 : Forces 13 101 11 [4,1,0,9,0,8,6,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step163873 : Forces 13 101 11 [4,1,10,9,0,8,6,7,0,3,0,2] [] Required := by
  refine priced 10004 [(541,p 0x19316a326250292714931118a40c51862882942),(270,p 0x19316a2a525025271a2948),(1081,p 0xc98b51325281a2948)] ?_
  decide +kernel

theorem step163874 : Forces 13 101 11 [4,1,0,9,10,8,6,7,0,3,0,2] [] Required := by
  refine priced 10000 [(278,p 0x64c5a8c98940a49c524c2c518828c2),(833,p 0x3262d464a4a0524e2c518828c2)] ?_
  decide +kernel

theorem step163875 : Forces 13 101 11 [4,1,0,9,0,8,6,7,10,3,0,2] [] Required := by
  refine collision 6 8 8 10 13 ?_
  decide +kernel

theorem step163876 : Forces 13 101 11 [4,1,0,9,0,8,6,7,0,3,10,2] [] Required := by
  refine collision 6 8 9 11 13 ?_
  decide +kernel

theorem step97921 : Forces 13 101 10 [4,1,0,9,0,8,6,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step163872 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163873⟩, True.intro⟩, step163874⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163875⟩, True.intro⟩, step163876⟩, True.intro⟩
  decide +kernel

theorem step97922 : Forces 13 101 10 [4,1,0,0,9,8,6,7,0,3,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step97923 : Forces 13 101 10 [4,1,0,0,0,8,6,7,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step97924 : Forces 13 101 10 [4,1,0,0,0,8,6,7,0,3,9,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step47853 : Forces 13 101 9 [4,1,0,0,0,8,6,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step97919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97920⟩, step97921⟩, step97922⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97923⟩, True.intro⟩, step97924⟩, True.intro⟩
  decide +kernel

theorem step47854 : Forces 13 101 9 [4,1,0,0,0,0,6,7,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41344f2c518828c2),(1,p 0x19316a18b4913cd24418820c2),(1,p 0xc98b50f34b1c318818c2)] ?_
  decide +kernel

theorem step47855 : Forces 13 101 9 [4,1,0,0,0,0,6,7,0,3,8,2] [] Required := by
  refine collision 6 8 9 12 13 ?_
  decide +kernel

theorem step20886 : Forces 13 101 8 [4,1,0,0,0,0,6,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step47849 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47850⟩, step47851⟩, step47852⟩, step47853⟩, True.intro⟩, True.intro⟩, step47854⟩, True.intro⟩, step47855⟩, True.intro⟩
  decide +kernel

theorem step20887 : Forces 13 101 8 [4,1,0,0,0,0,6,0,7,3,0,2] [] Required := by
  refine priced 10002 [(365,p 0xc98b50c5a4a9483913cf2c518828c2),(572,p 0xc98b50c5a4a9483913cf24418820c2),(313,p 0xc98b50c5a4a9483913cb24418820c2),(313,p 0xc98b50c5a4990838f3cb1c318818c2),(156,p 0x64c5a8890838f3c91c318818c2)] ?_
  decide +kernel

theorem step20888 : Forces 13 101 8 [4,1,0,0,0,0,6,0,0,3,7,2] [] Required := by
  refine priced 2 [(1,p 0x1544841c79658e18c4)] ?_
  decide +kernel

theorem step9282 : Forces 13 101 7 [4,1,0,0,0,0,6,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step20881 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20882⟩, step20883⟩, step20884⟩, step20885⟩, True.intro⟩, step20886⟩, step20887⟩, True.intro⟩, step20888⟩, True.intro⟩
  decide +kernel

theorem step20889 : Forces 13 101 8 [4,1,0,0,0,0,0,6,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a3262504d344f2c518828c2),(1,p 0x19316a324a504d13cd24418820c2),(1,p 0x19316a264a5044f34b1c318818c2)] ?_
  decide +kernel

theorem step20890 : Forces 13 101 8 [4,1,7,0,0,0,0,6,0,3,0,2] [] Required := by
  refine priced 80 [(1,p 0xc98b51931282a9a268c41862082902),(1,p 0xc98b51931282a8a268a41852082902),(11,p 0xc98b51529282289a58841842082102),(5,p 0xc98b51525282269a2108),(9,p 0x79a294a),(8,p 0x294a)] ?_
  decide +kernel

theorem step47856 : Forces 13 101 9 [4,1,0,7,0,0,0,6,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b5193128269a239482c518828c2),(1,p 0xc98b51925282689e314824418820c2),(1,p 0xc98b51325282279a29481c318818c2)] ?_
  decide +kernel

theorem step47857 : Forces 13 101 9 [4,1,8,7,0,0,0,6,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8c98941755320a41051862883142),(104,p 0x64c5a8c9894175531ca40e51862883142),(48,p 0x64c5a8c9894175511ca40e51862883142),(19,p 0x64c5a8c9894174511ca40e51852882942),(200,p 0x64c5a8c98941745118a40c51852882942),(200,p 0x64c5a8c98941545118a40c51852882942),(19,p 0x64c5a8c96941545118a40c51852882942),(19,p 0x64c5a8c96941144f18a40a51852882942),(57,p 0x19316a325a504513c52902946),(38,p 0x19316a3252504513c52902946),(19,p 0x19316a2a52504513452902946),(915,p 0xc98b50a4a489e314a)] ?_
  decide +kernel

theorem step47858 : Forces 13 101 9 [4,1,0,7,8,0,0,6,0,3,0,2] [] Required := by
  refine priced 20 [(1,p 0x64c5a8c989415448314418834618828c2),(1,p 0x64c5a8c98941544831439882c518828c2),(1,p 0x316b1e318c)] ?_
  decide +kernel

theorem step97925 : Forces 13 101 10 [4,1,0,7,0,8,0,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step97926 : Forces 13 101 10 [4,1,9,7,0,8,0,6,0,3,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a92731118a40c51862883142),(1,p 0x64c5a8a94941120e61e2948),(1,p 0x19316a2a4a50448398314a),(2,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step97927 : Forces 13 101 10 [4,1,0,7,9,8,0,6,0,3,0,2] [] Required := by
  refine priced 23 [(1,p 0x3262d464c4a0a94730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step163877 : Forces 13 101 11 [4,1,0,7,0,8,9,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step163878 : Forces 13 101 11 [4,1,10,7,0,8,9,6,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step163879 : Forces 13 101 11 [4,1,0,7,10,8,9,6,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step163880 : Forces 13 101 11 [4,1,0,7,0,8,9,6,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step163881 : Forces 13 101 11 [4,1,0,7,0,8,9,6,0,3,10,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step97928 : Forces 13 101 10 [4,1,0,7,0,8,9,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step163877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163878⟩, True.intro⟩, step163879⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163880⟩, True.intro⟩, step163881⟩, True.intro⟩
  decide +kernel

theorem step97929 : Forces 13 101 10 [4,1,0,7,0,8,0,6,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163882 : Forces 13 101 11 [4,1,0,7,0,8,0,6,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163883 : Forces 13 101 11 [4,1,10,7,0,8,0,6,0,3,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step163884 : Forces 13 101 11 [4,1,0,7,10,8,0,6,0,3,9,2] [] Required := by
  refine priced 11 [(1,p 0x64c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step403142 : Forces 13 101 14 [4,1,0,7,0,8,10,6,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403143 : Forces 13 101 14 [4,1,13,7,0,8,10,6,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step444349 : Forces 13 101 16 [4,1,0,7,13,8,10,6,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444350 : Forces 13 101 16 [4,1,15,7,13,8,10,6,0,3,9,2] [] Required := by
  refine collision 1 3 6 8 16 ?_
  decide +kernel

theorem step444351 : Forces 13 101 16 [4,1,0,7,13,8,10,6,15,3,9,2] [] Required := by
  refine collision 5 7 8 10 18 ?_
  decide +kernel

theorem step431726 : Forces 13 101 15 [4,1,0,7,13,8,10,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step444349 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444350⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444351⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403144 : Forces 13 101 14 [4,1,0,7,13,8,10,6,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step431726
  decide +kernel

theorem step403145 : Forces 13 101 14 [4,1,0,7,0,8,10,6,13,3,9,2] [] Required := by
  refine collision 6 8 8 10 16 ?_
  decide +kernel

theorem step347729 : Forces 13 101 13 [4,1,0,7,0,8,10,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step403142 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403143⟩, True.intro⟩, step403144⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403145⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250872 : Forces 13 101 12 [4,1,0,7,0,8,10,6,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step347729
  decide +kernel

theorem step163885 : Forces 13 101 11 [4,1,0,7,0,8,10,6,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step250872
  decide +kernel

theorem step163886 : Forces 13 101 11 [4,1,0,7,0,8,0,6,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step97930 : Forces 13 101 10 [4,1,0,7,0,8,0,6,0,3,9,2] [] Required := by
  refine splitGap ?_ step163882 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163883⟩, True.intro⟩, step163884⟩, True.intro⟩, step163885⟩, True.intro⟩, step163886⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47859 : Forces 13 101 9 [4,1,0,7,0,8,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step97925 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97926⟩, True.intro⟩, step97927⟩, True.intro⟩, step97928⟩, True.intro⟩, step97929⟩, True.intro⟩, step97930⟩, True.intro⟩
  decide +kernel

theorem step97931 : Forces 13 101 10 [4,1,0,7,0,0,8,6,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step97932 : Forces 13 101 10 [4,1,9,7,0,0,8,6,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 14 ?_
  decide +kernel

theorem step97933 : Forces 13 101 10 [4,1,0,7,9,0,8,6,0,3,0,2] [] Required := by
  refine priced 10001 [(556,p 0x3262d464c4a0524e4c831441882c518828c2),(555,p 0x3262d464a4a04a4e44831439882c518828c2),(2222,p 0x5ad6)] ?_
  decide +kernel

theorem step163887 : Forces 13 101 11 [4,1,0,7,0,9,8,6,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step163888 : Forces 13 101 11 [4,1,10,7,0,9,8,6,0,3,0,2] [] Required := by
  refine collision 2 4 5 7 17 ?_
  decide +kernel

theorem step163889 : Forces 13 101 11 [4,1,0,7,10,9,8,6,0,3,0,2] [] Required := by
  refine collision 3 5 5 7 17 ?_
  decide +kernel

theorem step163890 : Forces 13 101 11 [4,1,0,7,0,9,8,6,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step250873 : Forces 13 101 12 [4,1,0,7,0,9,8,6,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step250874 : Forces 13 101 12 [4,1,11,7,0,9,8,6,0,3,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step250875 : Forces 13 101 12 [4,1,0,7,11,9,8,6,0,3,10,2] [] Required := by
  refine priced 11 [(1,p 0xc98940a49c4a4c34618828c2)] ?_
  decide +kernel

theorem step250876 : Forces 13 101 12 [4,1,0,7,0,9,8,6,11,3,10,2] [] Required := by
  refine collision 6 8 8 10 14 ?_
  decide +kernel

theorem step163891 : Forces 13 101 11 [4,1,0,7,0,9,8,6,0,3,10,2] [] Required := by
  refine splitGap ?_ step250873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250874⟩, True.intro⟩, step250875⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250876⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97934 : Forces 13 101 10 [4,1,0,7,0,9,8,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step163887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163888⟩, True.intro⟩, step163889⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163890⟩, True.intro⟩, step163891⟩, True.intro⟩
  decide +kernel

theorem step97935 : Forces 13 101 10 [4,1,0,7,0,0,8,6,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step97936 : Forces 13 101 10 [4,1,0,7,0,0,8,6,0,3,9,2] [] Required := by
  refine collision 6 8 9 12 14 ?_
  decide +kernel

theorem step47860 : Forces 13 101 9 [4,1,0,7,0,0,8,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step97931 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97932⟩, True.intro⟩, step97933⟩, step97934⟩, True.intro⟩, True.intro⟩, step97935⟩, True.intro⟩, step97936⟩, True.intro⟩
  decide +kernel

theorem step47861 : Forces 13 101 9 [4,1,0,7,0,0,0,6,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d23168269a239482c518828c2),(1,p 0x3262d431692689e314824418820c2),(1,p 0x19316a2279a29481c318818c2)] ?_
  decide +kernel

theorem step47862 : Forces 13 101 9 [4,1,0,7,0,0,0,6,0,3,8,2] [] Required := by
  refine priced 10002 [(476,p 0x1931282a8a239482c518828c2),(476,p 0x1929282289e314824418820c2),(477,p 0x1729282289a294824418820c2),(1428,p 0x79a294a)] ?_
  decide +kernel

theorem step20891 : Forces 13 101 8 [4,1,0,7,0,0,0,6,0,3,0,2] [] Required := by
  refine splitGap ?_ step47856 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47857⟩, True.intro⟩, step47858⟩, step47859⟩, step47860⟩, True.intro⟩, step47861⟩, True.intro⟩, step47862⟩, True.intro⟩
  decide +kernel

end Pure13L101
