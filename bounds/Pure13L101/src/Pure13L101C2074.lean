import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step20873 : Forces 13 101 8 [4,1,0,0,0,6,0,0,0,3,0,2] [7] Required := by
  refine priced 18 [(1,p 0x19316a32ca649cc44f2c518828c2),(1,p 0x19316a329a641cc3cd24418820c2),(1,p 0x19316a269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step20874 : Forces 13 101 8 [4,1,7,0,0,6,0,0,0,3,0,2] [] Required := by
  refine priced 10001 [(417,p 0xc98b51965528e62278c41862083102),(46,p 0xc98b51965524e62278c41862083102),(231,p 0xc98b51555120e61e58841842082102),(139,p 0xc98b51555120e61a58841842082102),(232,p 0xc98b5154d120e61a58841842082102),(370,p 0xc98b5154d11ce61a2108),(602,p 0xc98b51544f1ce61a2108)] ?_
  decide +kernel

theorem step47807 : Forces 13 101 9 [4,1,0,7,0,6,0,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e62239482c518828c2),(1,p 0xc98b5194d320e61e314824418820c2),(1,p 0xc98b5134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step47808 : Forces 13 101 9 [4,1,8,7,0,6,0,0,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x64c5a8cb2b94731320a41051862883142),(104,p 0x64c5a8cb2b9473131ca40e51862883142),(48,p 0x64c5a8cb2b9473111ca40e51862883142),(19,p 0x64c5a8cb2b9073111ca40e51852882942),(200,p 0x64c5a8cb2b90731118a40c51852882942),(200,p 0x64c5a8cb2a90731118a40c51852882942),(19,p 0x64c5a8caea90731118a40c51852882942),(19,p 0x64c5a8cae890730f18a40a51852882942),(57,p 0x19316a32ba241cc3c52902946),(38,p 0x19316a32aa241cc3c52902946),(19,p 0x19316a2aaa241cc3452902946),(915,p 0x3262d4551447398314a)] ?_
  decide +kernel

theorem step47809 : Forces 13 101 9 [4,1,0,7,8,6,0,0,0,3,0,2] [] Required := by
  refine priced 10003 [(556,p 0x64c5a8cb2a92730839441c834618830c2),(370,p 0x64c5a8caa990730839439c82c518828c2),(185,p 0x19316a2a89e39cc),(370,p 0x64c5a8aa239ce),(186,p 0x64c5a89a239ce)] ?_
  decide +kernel

theorem step97835 : Forces 13 101 10 [4,1,0,7,0,6,8,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step97836 : Forces 13 101 10 [4,1,9,7,0,6,8,0,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step97837 : Forces 13 101 10 [4,1,0,7,9,6,8,0,0,3,0,2] [] Required := by
  refine priced 9998 [(333,p 0x3262d4659310714830a41442083c718838c2),(334,p 0xc98b51954941c420c24418820c2),(666,p 0x64c5a8aa2420e1c318818c2),(500,p 0x3262d455121070e18c4)] ?_
  decide +kernel

theorem step163811 : Forces 13 101 11 [4,1,0,7,0,6,8,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step163812 : Forces 13 101 11 [4,1,10,7,0,6,8,9,0,3,0,2] [] Required := by
  refine collision 2 4 6 8 17 ?_
  decide +kernel

theorem step163813 : Forces 13 101 11 [4,1,0,7,10,6,8,9,0,3,0,2] [] Required := by
  refine collision 3 5 6 8 17 ?_
  decide +kernel

theorem step163814 : Forces 13 101 11 [4,1,0,7,0,6,8,9,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step250865 : Forces 13 101 12 [4,1,0,7,0,6,8,9,0,3,10,2] [11] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step250866 : Forces 13 101 12 [4,1,11,7,0,6,8,9,0,3,10,2] [] Required := by
  refine collision 1 3 10 12 12 ?_
  decide +kernel

theorem step250867 : Forces 13 101 12 [4,1,0,7,11,6,8,9,0,3,10,2] [] Required := by
  refine collision 4 6 6 8 17 ?_
  decide +kernel

theorem step250868 : Forces 13 101 12 [4,1,0,7,0,6,8,9,11,3,10,2] [] Required := by
  refine collision 5 7 8 10 14 ?_
  decide +kernel

theorem step163815 : Forces 13 101 11 [4,1,0,7,0,6,8,9,0,3,10,2] [] Required := by
  refine splitGap ?_ step250865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step250866⟩, True.intro⟩, step250867⟩, True.intro⟩, True.intro⟩, True.intro⟩, step250868⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step97838 : Forces 13 101 10 [4,1,0,7,0,6,8,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step163811 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163812⟩, True.intro⟩, step163813⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163814⟩, True.intro⟩, step163815⟩, True.intro⟩
  decide +kernel

theorem step97839 : Forces 13 101 10 [4,1,0,7,0,6,8,0,9,3,0,2] [] Required := by
  refine priced 10005 [(152,p 0x3262d4316932620e2d062a49483c718838c2),(227,p 0x3262d431692a520e25061e394824418820c2),(1060,p 0x3262d43169264a0e21061e314824418820c2),(303,p 0xc5ac294a)] ?_
  decide +kernel

theorem step97840 : Forces 13 101 10 [4,1,0,7,0,6,8,0,0,3,9,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step47810 : Forces 13 101 9 [4,1,0,7,0,6,8,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step97835 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97836⟩, True.intro⟩, step97837⟩, True.intro⟩, True.intro⟩, step97838⟩, step97839⟩, True.intro⟩, step97840⟩, True.intro⟩
  decide +kernel

theorem step97841 : Forces 13 101 10 [4,1,0,7,0,6,0,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step97842 : Forces 13 101 10 [4,1,9,7,0,6,0,8,0,3,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a92731118a40c51862883142),(1,p 0x64c5a8a94941120e61e2948),(1,p 0x19316a2a4a50448398314a),(2,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step97843 : Forces 13 101 10 [4,1,0,7,9,6,0,8,0,3,0,2] [] Required := by
  refine priced 23 [(1,p 0x3262d464c4a0a94730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step97844 : Forces 13 101 10 [4,1,0,7,0,6,9,8,0,3,0,2] [] Required := by
  refine priced 10000 [(435,p 0x3262d464c4a0524e292622414834618828c2),(435,p 0xc98b51929281e314824418820c2),(434,p 0xc98b51729281e314824418820c2)] ?_
  decide +kernel

theorem step97845 : Forces 13 101 10 [4,1,0,7,0,6,0,8,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step97846 : Forces 13 101 10 [4,1,0,7,0,6,0,8,0,3,9,2] [] Required := by
  refine priced 10002 [(1667,p 0xc94941120e61e314824418820c2),(1666,p 0x739c294a)] ?_
  decide +kernel

theorem step47811 : Forces 13 101 9 [4,1,0,7,0,6,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step97841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97842⟩, True.intro⟩, step97843⟩, True.intro⟩, step97844⟩, True.intro⟩, step97845⟩, True.intro⟩, step97846⟩, True.intro⟩
  decide +kernel

theorem step47812 : Forces 13 101 9 [4,1,0,7,0,6,0,0,8,3,0,2] [] Required := by
  refine priced 10003 [(112,p 0x64c5a862d265528e622394834618830c2),(113,p 0x64c5a862d265524e622394834618828c2),(224,p 0x64c5a862d255320e61e394824418820c2),(1012,p 0x64c5a862d255320e61e314824418820c2),(786,p 0xb5ac294a)] ?_
  decide +kernel

theorem step47813 : Forces 13 101 9 [4,1,0,7,0,6,0,0,0,3,8,2] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e314824418820c2),(833,p 0x113c7398314a),(833,p 0x4210)] ?_
  decide +kernel

theorem step20875 : Forces 13 101 8 [4,1,0,7,0,6,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step47807 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47808⟩, True.intro⟩, step47809⟩, True.intro⟩, step47810⟩, step47811⟩, step47812⟩, True.intro⟩, step47813⟩, True.intro⟩
  decide +kernel

theorem step47814 : Forces 13 101 9 [4,1,0,0,7,6,0,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51965324e610728f2c518828c2),(1,p 0xc98b5194d320e60e728d24418820c2),(1,p 0x64c5a89a688e730b1c318818c2)] ?_
  decide +kernel

theorem step47815 : Forces 13 101 9 [4,1,8,0,7,6,0,0,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 13 ?_
  decide +kernel

theorem step47816 : Forces 13 101 9 [4,1,0,8,7,6,0,0,0,3,0,2] [] Required := by
  refine priced 10003 [(556,p 0x64c5a8cb2a92730839441c834618830c2),(370,p 0x64c5a8caa990730839439c82c518828c2),(185,p 0x19316a2a89e39cc),(370,p 0x64c5a8aa239ce),(186,p 0x64c5a89a239ce)] ?_
  decide +kernel

theorem step47817 : Forces 13 101 9 [4,1,0,0,7,6,8,0,0,3,0,2] [] Required := by
  refine priced 9998 [(256,p 0x64c5a8cb2620e2d061482913c718838c2),(257,p 0x64c5a8caa4a0e210610828f24418820c2),(256,p 0x3262d4655250710830f24418820c2),(1026,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step97847 : Forces 13 101 10 [4,1,0,0,7,6,0,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step97848 : Forces 13 101 10 [4,1,9,0,7,6,0,8,0,3,0,2] [] Required := by
  refine priced 16 [(1,p 0x3262d464c4a0a92730839468c41862082902),(1,p 0x19316a2a525044839839ca2c420c2104),(1,p 0x19316a12948839c2108)] ?_
  decide +kernel

theorem step97849 : Forces 13 101 10 [4,1,0,9,7,6,0,8,0,3,0,2] [] Required := by
  refine priced 23 [(1,p 0x3262d464c4a0a94730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step97850 : Forces 13 101 10 [4,1,0,0,7,6,9,8,0,3,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step97851 : Forces 13 101 10 [4,1,0,0,7,6,0,8,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step163816 : Forces 13 101 11 [4,1,0,0,7,6,0,8,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e610728f2c518828c2),(1,p 0xc92941320e60e728d24418820c2),(1,p 0x4c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step163817 : Forces 13 101 11 [4,1,10,0,7,6,0,8,0,3,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step163818 : Forces 13 101 11 [4,1,0,10,7,6,0,8,0,3,9,2] [] Required := by
  refine priced 11 [(1,p 0x64c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step163819 : Forces 13 101 11 [4,1,0,0,7,6,10,8,0,3,9,2] [] Required := by
  refine priced 10002 [(667,p 0x19312814938d2c518820c2),(666,p 0xa92940b1c318818c2),(1334,p 0x94a448e18c4),(2000,p 0x2108)] ?_
  decide +kernel

theorem step163820 : Forces 13 101 11 [4,1,0,0,7,6,0,8,10,3,9,2] [] Required := by
  refine collision 4 6 8 10 13 ?_
  decide +kernel

theorem step97852 : Forces 13 101 10 [4,1,0,0,7,6,0,8,0,3,9,2] [] Required := by
  refine splitGap ?_ step163816 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163817⟩, step163818⟩, True.intro⟩, True.intro⟩, step163819⟩, True.intro⟩, step163820⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47818 : Forces 13 101 9 [4,1,0,0,7,6,0,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step97847 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97848⟩, step97849⟩, True.intro⟩, True.intro⟩, step97850⟩, True.intro⟩, step97851⟩, True.intro⟩, step97852⟩, True.intro⟩
  decide +kernel

theorem step47819 : Forces 13 101 9 [4,1,0,0,7,6,0,0,8,3,0,2] [] Required := by
  refine priced 10000 [(526,p 0x64c5a862d265528e612728f34618830c2),(263,p 0x64c5a862d255120e60e728d24418818c2),(264,p 0x64c5a862d254f1ce60e728d1c318818c2),(263,p 0x64c5a862d24cf1ce60e728d1c318818c2),(263,p 0x3262d44cf1ce60e72891c318818c2)] ?_
  decide +kernel

theorem step47820 : Forces 13 101 9 [4,1,0,0,7,6,0,0,0,3,8,2] [] Required := by
  refine collision 4 6 9 12 13 ?_
  decide +kernel

theorem step20876 : Forces 13 101 8 [4,1,0,0,7,6,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step47814 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47815⟩, step47816⟩, True.intro⟩, True.intro⟩, step47817⟩, step47818⟩, step47819⟩, True.intro⟩, step47820⟩, True.intro⟩
  decide +kernel

theorem step47821 : Forces 13 101 9 [4,1,0,0,0,6,7,0,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c44f2c518828c2),(1,p 0xc98b5194c941c420c3cd24418820c2),(1,p 0x64c5a89a6420e34b1c318818c2)] ?_
  decide +kernel

theorem step47822 : Forces 13 101 9 [4,1,8,0,0,6,7,0,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 13 ?_
  decide +kernel

theorem step97853 : Forces 13 101 10 [4,1,0,8,0,6,7,0,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8cb24a0e25062239482c518828c2),(1,p 0x64c5a8ca64a0e21061e314824418820c2),(1,p 0x3262d44d321071a29481c318818c2)] ?_
  decide +kernel

theorem step97854 : Forces 13 101 10 [4,1,9,8,0,6,7,0,0,3,0,2] [] Required := by
  refine priced 10000 [(48,p 0x3262d46592d0714831320a41051862883142),(104,p 0x3262d46592d071483131ca40e51862883142),(48,p 0x3262d46592d071483111ca40e51862883142),(19,p 0x3262d46592d071083111ca40e51852882942),(200,p 0x3262d46592d0710831118a40c51852882942),(200,p 0x3262d4659290710831118a40c51852882942),(19,p 0x3262d4657290710831118a40c51852882942),(19,p 0x3262d4657210710830f18a40a51852882942),(57,p 0xc98b5195c841c420c3c52902946),(38,p 0xc98b51954841c420c3c52902946),(19,p 0xc98b51554841c420c3452902946),(915,p 0xc98b51544841c314a)] ?_
  decide +kernel

theorem step97855 : Forces 13 101 10 [4,1,0,8,9,6,7,0,0,3,0,2] [] Required := by
  refine priced 9998 [(333,p 0x3262d4659310714830a41442083c718838c2),(334,p 0xc98b51954941c420c24418820c2),(666,p 0x64c5a8aa2420e1c318818c2),(500,p 0x3262d455121070e18c4)] ?_
  decide +kernel

theorem step163821 : Forces 13 101 11 [4,1,0,8,0,6,7,9,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step163822 : Forces 13 101 11 [4,1,10,8,0,6,7,9,0,3,0,2] [] Required := by
  refine priced 10004 [(541,p 0x19316a326250292714931118a40c51862882942),(270,p 0x19316a2a525025271a2948),(1081,p 0xc98b51325281a2948)] ?_
  decide +kernel

theorem step163823 : Forces 13 101 11 [4,1,0,8,10,6,7,9,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step163824 : Forces 13 101 11 [4,1,0,8,0,6,7,9,10,3,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step163825 : Forces 13 101 11 [4,1,0,8,0,6,7,9,0,3,10,2] [] Required := by
  refine collision 5 7 9 11 13 ?_
  decide +kernel

theorem step97856 : Forces 13 101 10 [4,1,0,8,0,6,7,9,0,3,0,2] [] Required := by
  refine splitGap ?_ step163821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163822⟩, True.intro⟩, step163823⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163824⟩, True.intro⟩, step163825⟩, True.intro⟩
  decide +kernel

theorem step97857 : Forces 13 101 10 [4,1,0,8,0,6,7,0,9,3,0,2] [] Required := by
  refine priced 10005 [(152,p 0x3262d4316932620e2d062a49483c718838c2),(227,p 0x3262d431692a520e25061e394824418820c2),(1060,p 0x3262d43169264a0e21061e314824418820c2),(303,p 0xc5ac294a)] ?_
  decide +kernel

theorem step97858 : Forces 13 101 10 [4,1,0,8,0,6,7,0,0,3,9,2] [] Required := by
  refine priced 10002 [(833,p 0xcaa4a0e21061e314824418820c2),(834,p 0xca6420e21061e314824418820c2),(1666,p 0x8420294a)] ?_
  decide +kernel

theorem step47823 : Forces 13 101 9 [4,1,0,8,0,6,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step97853 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97854⟩, True.intro⟩, step97855⟩, True.intro⟩, True.intro⟩, step97856⟩, step97857⟩, True.intro⟩, step97858⟩, True.intro⟩
  decide +kernel

theorem step47824 : Forces 13 101 9 [4,1,0,0,8,6,7,0,0,3,0,2] [] Required := by
  refine priced 9998 [(256,p 0x64c5a8cb2620e2d061482913c718838c2),(257,p 0x64c5a8caa4a0e210610828f24418820c2),(256,p 0x3262d4655250710830f24418820c2),(1026,p 0x19316a2a890838b1c318818c2)] ?_
  decide +kernel

theorem step97859 : Forces 13 101 10 [4,1,0,0,0,6,7,8,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step97860 : Forces 13 101 10 [4,1,9,0,0,6,7,8,0,3,0,2] [] Required := by
  refine priced 8 [(1,p 0x19316a2a525025271e58841842082102),(1,p 0x64c5a8a92940f24420c2104)] ?_
  decide +kernel

theorem step163826 : Forces 13 101 11 [4,1,0,9,0,6,7,8,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step163827 : Forces 13 101 11 [4,1,10,9,0,6,7,8,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step163828 : Forces 13 101 11 [4,1,0,9,10,6,7,8,0,3,0,2] [] Required := by
  refine priced 33 [(2,p 0xc98b519312818938a4984a4a3c718830c2),(1,p 0x19316a2a4a5024418818c2)] ?_
  decide +kernel

theorem step163829 : Forces 13 101 11 [4,1,0,9,0,6,7,8,10,3,0,2] [] Required := by
  refine collision 5 7 8 10 13 ?_
  decide +kernel

theorem step163830 : Forces 13 101 11 [4,1,0,9,0,6,7,8,0,3,10,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step97861 : Forces 13 101 10 [4,1,0,9,0,6,7,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step163826 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163827⟩, True.intro⟩, step163828⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163829⟩, True.intro⟩, step163830⟩, True.intro⟩
  decide +kernel

theorem step97862 : Forces 13 101 10 [4,1,0,0,9,6,7,8,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step97863 : Forces 13 101 10 [4,1,0,0,0,6,7,8,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step97864 : Forces 13 101 10 [4,1,0,0,0,6,7,8,0,3,9,2] [] Required := by
  refine priced 9998 [(588,p 0xc98940c49c4a4c44f2c518828c2),(2353,p 0x25291648e18c4),(1765,p 0x162108)] ?_
  decide +kernel

theorem step47825 : Forces 13 101 9 [4,1,0,0,0,6,7,8,0,3,0,2] [] Required := by
  refine splitGap ?_ step97859 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97860⟩, step97861⟩, step97862⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97863⟩, True.intro⟩, step97864⟩, True.intro⟩
  decide +kernel

theorem step47826 : Forces 13 101 9 [4,1,0,0,0,6,7,0,8,3,0,2] [] Required := by
  refine priced 10002 [(98,p 0x64c5a862d264c41c620c5513c718830c2),(392,p 0x64c5a862d254a41c420c3cd24418820c2),(686,p 0x64c5a862d24c941c420c3cd24418820c2),(393,p 0x64c5a862d24c941c420c3cd24418818c2)] ?_
  decide +kernel

theorem step47827 : Forces 13 101 9 [4,1,0,0,0,6,7,0,0,3,8,2] [] Required := by
  refine collision 5 7 9 12 13 ?_
  decide +kernel

theorem step20877 : Forces 13 101 8 [4,1,0,0,0,6,7,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step47821 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47822⟩, step47823⟩, step47824⟩, True.intro⟩, True.intro⟩, step47825⟩, step47826⟩, True.intro⟩, step47827⟩, True.intro⟩
  decide +kernel

theorem step47828 : Forces 13 101 9 [4,1,0,0,0,6,0,7,0,3,0,2] [8] Required := by
  refine priced 18 [(1,p 0xc98b51931282649cc44f2c518828c2),(1,p 0xc98b51925282641cc3cd24418820c2),(1,p 0xc98b51325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step47829 : Forces 13 101 9 [4,1,8,0,0,6,0,7,0,3,0,2] [] Required := by
  refine priced 10000 [(192,p 0x64c5a8c98941528e62278c41862083102),(193,p 0x64c5a8a94941120e61e58841842082102),(1153,p 0x64c5a8a94941120e61a58841842082102),(770,p 0x64c5a8a9294111ce61a2108),(1730,p 0x294a)] ?_
  decide +kernel

theorem step97865 : Forces 13 101 10 [4,1,0,8,0,6,0,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e62239482c518828c2),(1,p 0x64c5a8c92941320e61e314824418820c2),(1,p 0x64c5a899294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step97866 : Forces 13 101 10 [4,1,9,8,0,6,0,7,0,3,0,2] [] Required := by
  refine priced 20 [(1,p 0x3262d464c4a0a92731118a40c51862883142),(1,p 0x64c5a8a94941120e61e2948),(1,p 0x19316a2a4a50448398314a),(2,p 0x316b12948739c294a)] ?_
  decide +kernel

theorem step97867 : Forces 13 101 10 [4,1,0,8,9,6,0,7,0,3,0,2] [] Required := by
  refine priced 23 [(1,p 0x3262d464c4a0a94730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step163831 : Forces 13 101 11 [4,1,0,8,0,6,9,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step163832 : Forces 13 101 11 [4,1,10,8,0,6,9,7,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 15 ?_
  decide +kernel

theorem step163833 : Forces 13 101 11 [4,1,0,8,10,6,9,7,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 16 ?_
  decide +kernel

theorem step163834 : Forces 13 101 11 [4,1,0,8,0,6,9,7,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step163835 : Forces 13 101 11 [4,1,0,8,0,6,9,7,0,3,10,2] [] Required := by
  refine collision 5 7 9 12 15 ?_
  decide +kernel

theorem step97868 : Forces 13 101 10 [4,1,0,8,0,6,9,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step163831 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163832⟩, True.intro⟩, step163833⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163834⟩, True.intro⟩, step163835⟩, True.intro⟩
  decide +kernel

theorem step97869 : Forces 13 101 10 [4,1,0,8,0,6,0,7,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e62239482c518828c2),(1,p 0x19316a18b49320e61e314824418820c2),(1,p 0xc98b5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163836 : Forces 13 101 11 [4,1,0,8,0,6,0,7,0,3,9,2] [10] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step163837 : Forces 13 101 11 [4,1,10,8,0,6,0,7,0,3,9,2] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step403134 : Forces 13 101 14 [4,1,0,8,10,6,0,7,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a0992730839439c82c518828c2),(1,p 0x324a504c839839ca24418820c2),(1,p 0x1325282239cc1c318818c2)] ?_
  decide +kernel

theorem step403135 : Forces 13 101 14 [4,1,13,8,10,6,0,7,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step444343 : Forces 13 101 16 [4,1,0,8,10,6,13,7,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444344 : Forces 13 101 16 [4,1,15,8,10,6,13,7,0,3,9,2] [] Required := by
  refine collision 0 3 6 8 20 ?_
  decide +kernel

theorem step444345 : Forces 13 101 16 [4,1,0,8,10,6,13,7,15,3,9,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step431724 : Forces 13 101 15 [4,1,0,8,10,6,13,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step444343 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444344⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444345⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403136 : Forces 13 101 14 [4,1,0,8,10,6,13,7,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step431724
  decide +kernel

theorem step403137 : Forces 13 101 14 [4,1,0,8,10,6,0,7,13,3,9,2] [] Required := by
  refine collision 4 6 8 10 16 ?_
  decide +kernel

theorem step347722 : Forces 13 101 13 [4,1,0,8,10,6,0,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step403134 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403135⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403136⟩, True.intro⟩, step403137⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250869 : Forces 13 101 12 [4,1,0,8,10,6,0,7,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step347722
  decide +kernel

theorem step163838 : Forces 13 101 11 [4,1,0,8,10,6,0,7,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step250869
  decide +kernel

theorem step403138 : Forces 13 101 14 [4,1,0,8,0,6,10,7,0,3,9,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403139 : Forces 13 101 14 [4,1,13,8,0,6,10,7,0,3,9,2] [] Required := by
  refine collision 1 3 9 12 14 ?_
  decide +kernel

theorem step444346 : Forces 13 101 16 [4,1,0,8,13,6,10,7,0,3,9,2] [15] Required := by
  refine priced 18 [(1,p 0xc98940949c4a4c2c518828c2),(1,p 0x6494a04a4e24418820c2),(1,p 0x264a501c318818c2)] ?_
  decide +kernel

theorem step444347 : Forces 13 101 16 [4,1,15,8,13,6,10,7,0,3,9,2] [] Required := by
  refine collision 2 4 5 8 23 ?_
  decide +kernel

theorem step444348 : Forces 13 101 16 [4,1,0,8,13,6,10,7,15,3,9,2] [] Required := by
  refine collision 4 7 8 12 29 ?_
  decide +kernel

theorem step431725 : Forces 13 101 15 [4,1,0,8,13,6,10,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step444346 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444347⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step444348⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403140 : Forces 13 101 14 [4,1,0,8,13,6,10,7,0,3,9,2] [] Required := by
  refine advance 9 12 ?_ step431725
  decide +kernel

theorem step403141 : Forces 13 101 14 [4,1,0,8,0,6,10,7,13,3,9,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step347723 : Forces 13 101 13 [4,1,0,8,0,6,10,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step403138 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403139⟩, True.intro⟩, step403140⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403141⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step250870 : Forces 13 101 12 [4,1,0,8,0,6,10,7,0,3,9,2] [] Required := by
  refine advance 9 11 ?_ step347723
  decide +kernel

theorem step163839 : Forces 13 101 11 [4,1,0,8,0,6,10,7,0,3,9,2] [] Required := by
  refine advance 10 12 ?_ step250870
  decide +kernel

theorem step163840 : Forces 13 101 11 [4,1,0,8,0,6,0,7,10,3,9,2] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step97870 : Forces 13 101 10 [4,1,0,8,0,6,0,7,0,3,9,2] [] Required := by
  refine splitGap ?_ step163836 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163837⟩, True.intro⟩, step163838⟩, True.intro⟩, step163839⟩, True.intro⟩, step163840⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step47830 : Forces 13 101 9 [4,1,0,8,0,6,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step97865 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97866⟩, True.intro⟩, step97867⟩, True.intro⟩, step97868⟩, True.intro⟩, step97869⟩, True.intro⟩, step97870⟩, True.intro⟩
  decide +kernel

theorem step97871 : Forces 13 101 10 [4,1,0,0,8,6,0,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98941324e610728f2c518828c2),(1,p 0x64c5a8c92941320e60e728d24418820c2),(1,p 0x3262d44c94a088e730b1c318818c2)] ?_
  decide +kernel

theorem step97872 : Forces 13 101 10 [4,1,9,0,8,6,0,7,0,3,0,2] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step97873 : Forces 13 101 10 [4,1,0,9,8,6,0,7,0,3,0,2] [] Required := by
  refine priced 23 [(1,p 0x3262d464c4a0a94730839441c834618830c2),(1,p 0x3262d464c4a0a92730839441c834618828c2)] ?_
  decide +kernel

theorem step97874 : Forces 13 101 10 [4,1,0,0,8,6,9,7,0,3,0,2] [] Required := by
  refine priced 10005 [(385,p 0x3262d464c4a0624e29261492913c718830c2),(769,p 0x64c5a8a92940d1c318818c2),(769,p 0x19316a14948b1c318818c2)] ?_
  decide +kernel

theorem step97875 : Forces 13 101 10 [4,1,0,0,8,6,0,7,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b41324e610728f2c518828c2),(1,p 0x19316a18b49320e60e728d24418820c2),(1,p 0x64c5a888e730b1c318818c2)] ?_
  decide +kernel

theorem step97876 : Forces 13 101 10 [4,1,0,0,8,6,0,7,0,3,9,2] [] Required := by
  refine collision 4 6 9 12 14 ?_
  decide +kernel

theorem step47831 : Forces 13 101 9 [4,1,0,0,8,6,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step97871 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97872⟩, step97873⟩, True.intro⟩, True.intro⟩, step97874⟩, True.intro⟩, step97875⟩, True.intro⟩, step97876⟩, True.intro⟩
  decide +kernel

theorem step97877 : Forces 13 101 10 [4,1,0,0,0,6,8,7,0,3,0,2] [9] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c4a4c44f2c518828c2),(1,p 0x3262d46494a04a4e3cd24418820c2),(1,p 0x19316a264a5034b1c318818c2)] ?_
  decide +kernel

theorem step97878 : Forces 13 101 10 [4,1,9,0,0,6,8,7,0,3,0,2] [] Required := by
  refine collision 0 3 5 7 14 ?_
  decide +kernel

theorem step163841 : Forces 13 101 11 [4,1,0,9,0,6,8,7,0,3,0,2] [10] Required := by
  refine priced 18 [(1,p 0x3262d464c4a04a4e25262239482c518828c2),(1,p 0x19316a324a5025271e314824418820c2),(1,p 0xc98b51325281a29481c318818c2)] ?_
  decide +kernel

theorem step163842 : Forces 13 101 11 [4,1,10,9,0,6,8,7,0,3,0,2] [] Required := by
  refine collision 0 3 6 8 15 ?_
  decide +kernel

theorem step163843 : Forces 13 101 11 [4,1,0,9,10,6,8,7,0,3,0,2] [] Required := by
  refine priced 33 [(2,p 0xc98b519312818938a4984a4a3c718830c2),(1,p 0x19316a2a4a5024418818c2)] ?_
  decide +kernel

theorem step163844 : Forces 13 101 11 [4,1,0,9,0,6,8,7,10,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682239482c518828c2),(1,p 0x3262d431691e314824418820c2),(1,p 0x19316a1a29481c318818c2)] ?_
  decide +kernel

theorem step163845 : Forces 13 101 11 [4,1,0,9,0,6,8,7,0,3,10,2] [] Required := by
  refine collision 6 8 9 12 15 ?_
  decide +kernel

theorem step97879 : Forces 13 101 10 [4,1,0,9,0,6,8,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step163841 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step163842⟩, True.intro⟩, step163843⟩, True.intro⟩, True.intro⟩, True.intro⟩, step163844⟩, True.intro⟩, step163845⟩, True.intro⟩
  decide +kernel

theorem step97880 : Forces 13 101 10 [4,1,0,0,9,6,8,7,0,3,0,2] [] Required := by
  refine collision 4 6 6 8 15 ?_
  decide +kernel

theorem step97881 : Forces 13 101 10 [4,1,0,0,0,6,8,7,9,3,0,2] [] Required := by
  refine priced 18 [(1,p 0xc98b50c5a462d044f2c518828c2),(1,p 0x64c5a862d23cd24418820c2),(1,p 0x3262d434b1c318818c2)] ?_
  decide +kernel

theorem step97882 : Forces 13 101 10 [4,1,0,0,0,6,8,7,0,3,9,2] [] Required := by
  refine collision 5 7 9 12 14 ?_
  decide +kernel

theorem step47832 : Forces 13 101 9 [4,1,0,0,0,6,8,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step97877 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step97878⟩, step97879⟩, step97880⟩, True.intro⟩, True.intro⟩, True.intro⟩, step97881⟩, True.intro⟩, step97882⟩, True.intro⟩
  decide +kernel

theorem step47833 : Forces 13 101 9 [4,1,0,0,0,6,0,7,8,3,0,2] [] Required := by
  refine priced 18 [(1,p 0x64c5a862d231682649cc44f2c518828c2),(1,p 0x3262d431692641cc3cd24418820c2),(1,p 0x19316a2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step47834 : Forces 13 101 9 [4,1,0,0,0,6,0,7,0,3,8,2] [] Required := by
  refine priced 10002 [(714,p 0x1929282241cc3cd24418820c2),(715,p 0x1929282241cc3cd24418818c2),(714,p 0x29292239cc34b1c318818c2),(714,p 0x1ce7162108)] ?_
  decide +kernel

theorem step20878 : Forces 13 101 8 [4,1,0,0,0,6,0,7,0,3,0,2] [] Required := by
  refine splitGap ?_ step47828 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step47829⟩, step47830⟩, step47831⟩, True.intro⟩, step47832⟩, True.intro⟩, step47833⟩, True.intro⟩, step47834⟩, True.intro⟩
  decide +kernel

theorem step20879 : Forces 13 101 8 [4,1,0,0,0,6,0,0,7,3,0,2] [] Required := by
  refine priced 10000 [(93,p 0xc98b50c5a4cb261cc54f34618830c2),(233,p 0xc98b50c5a4caa51cc4cf34618828c2),(497,p 0xc98b50c5a4aa641cc3cd24418820c2),(295,p 0xc98b50c5a4aa239cc3cd24418818c2),(155,p 0xc98b50c5a49a239cc3cd24418818c2),(171,p 0xc98b50c5a49a239cc3cb24418818c2),(78,p 0x64c5a899e39cc3491c318818c2)] ?_
  decide +kernel

theorem step20880 : Forces 13 101 8 [4,1,0,0,0,6,0,0,0,3,7,2] [] Required := by
  refine priced 9 [(1,p 0x32ba241cc3cd24418820c2),(1,p 0x2a8a239cc34b1c318818c2),(1,p 0x111ce7162108)] ?_
  decide +kernel

theorem step9281 : Forces 13 101 7 [4,1,0,0,0,6,0,0,0,3,0,2] [] Required := by
  refine splitGap ?_ step20873 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step20874⟩, step20875⟩, step20876⟩, True.intro⟩, step20877⟩, step20878⟩, step20879⟩, True.intro⟩, step20880⟩, True.intro⟩
  decide +kernel

end Pure13L101
