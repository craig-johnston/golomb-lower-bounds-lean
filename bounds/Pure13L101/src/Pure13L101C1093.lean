import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step2873 : Forces 13 101 6 [1,0,0,3,5,0,4,0,0,0,0,2] [] Required := by
  refine priced 10002 [(105,p 0x1965964b41c99062883106962882),(316,p 0x196595ca41c89062883106962882),(316,p 0x196595ca41c89062883105962882),(316,p 0x1965954941c89062873105962882),(52,p 0x1965544841c78e628731048a1082),(737,p 0x65525290a1082)] ?_
  decide +kernel

theorem step7165 : Forces 13 101 7 [1,0,0,3,0,5,4,0,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965964941c4a0c4472905962882),(1,p 0x196594c941c420c3c62904922082),(1,p 0xcb29a6420e34529038e1882)] ?_
  decide +kernel

theorem step7166 : Forces 13 101 7 [1,6,0,3,0,5,4,0,0,0,0,2] [] Required := by
  refine priced 10003 [(556,p 0xcb2caa4a0e25061e394824418820c2),(1111,p 0xcb2ba64a0e21061e394824418820c2),(555,p 0x64a5284210)] ?_
  decide +kernel

theorem step7167 : Forces 13 101 7 [1,0,6,3,0,5,4,0,0,0,0,2] [] Required := by
  refine collision 2 4 5 7 9 ?_
  decide +kernel

theorem step7168 : Forces 13 101 7 [1,0,0,3,6,5,4,0,0,0,0,2] [] Required := by
  refine collision 3 5 5 7 9 ?_
  decide +kernel

theorem step7169 : Forces 13 101 7 [1,0,0,3,0,5,4,6,0,0,0,2] [] Required := by
  refine priced 9999 [(200,p 0xcb2c98940c49c624c4c92908a24082),(400,p 0xcb2c98940a49c524c4482906922082),(533,p 0x6594c94a04a4e3452904922082),(800,p 0x19294a0a1082)] ?_
  decide +kernel

theorem step7170 : Forces 13 101 7 [1,0,0,3,0,5,4,0,6,0,0,2] [] Required := by
  refine priced 9998 [(164,p 0xcb2629254941c4a0c44729079a3082),(984,p 0xcb2629254941c4a0c3c72904922082),(163,p 0xcb262924c941c4a0c3c72904922082),(164,p 0xcb262924c941c420c3c62904922082)] ?_
  decide +kernel

theorem step15588 : Forces 13 101 8 [1,0,0,3,0,5,4,0,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51964941c4a0c4472905962882),(1,p 0xc98b5194c941c420c3c62904922082),(1,p 0x64c5a89a6420e34529038e1882)] ?_
  decide +kernel

theorem step15589 : Forces 13 101 8 [1,7,0,3,0,5,4,0,0,6,0,2] [] Required := by
  refine priced 10000 [(110,p 0x64c5a8cb2620e29062241483c618830c2),(1044,p 0x64c5a8caa4a0e21061e394824418820c2),(165,p 0x64c5a8aa6420e21061e394824418820c2),(219,p 0x64c5a8aa6420e21061e314824418820c2),(550,p 0xc5ac4210)] ?_
  decide +kernel

theorem step15590 : Forces 13 101 8 [1,0,7,3,0,5,4,0,0,6,0,2] [] Required := by
  refine priced 9998 [(169,p 0x64c5a8cb2620e310626414820a31e3882),(106,p 0x64c5a8cb2520e290622414820a31e3882),(975,p 0x3262d4653250710830f18a4122082),(424,p 0x325ad421080a1082)] ?_
  decide +kernel

theorem step15591 : Forces 13 101 8 [1,0,0,3,7,5,4,0,0,6,0,2] [] Required := by
  refine priced 9998 [(45,p 0x64c5a8cb25a0e2d0612828841079a3082),(128,p 0x64c5a8cb25a0e2d0610828841069a3082),(45,p 0x3262d4659290714830841469a3082),(21,p 0x3262d465921071083084146922082),(12,p 0x3262d465921071083084144922082),(145,p 0x19316a32c9083884184922082),(160,p 0x19316a32a9083884184922082),(602,p 0x19316a2ea9083884184922082),(21,p 0x19316a2ea90838841848e1882),(157,p 0x19316a2ea90838841838e1882),(20,p 0x19316a2e990838841838e1882),(140,p 0x19316a2e890838841838e1882),(66,p 0x19316a26890838841838e1882),(140,p 0x3262d44c842038e1882)] ?_
  decide +kernel

theorem step15592 : Forces 13 101 8 [1,0,0,3,0,5,4,7,0,6,0,2] [] Required := by
  refine priced 10003 [(676,p 0x64c5a8c98940b49c524c4482907962882),(405,p 0x19316a2a4a503452904922082),(68,p 0x64c5a848a1082),(1013,p 0x316b0a1082)] ?_
  decide +kernel

theorem step15593 : Forces 13 101 8 [1,0,0,3,0,5,4,0,7,6,0,2] [] Required := by
  refine priced 10002 [(463,p 0x64c5a862d254a41c4a0c4472905922082),(93,p 0x64c5a862d24c941c420c3c72904922082),(1018,p 0x64c5a862d24c941c420c3c62904922082),(93,p 0x3262d4316926420e3c629038a1082)] ?_
  decide +kernel

theorem step15594 : Forces 13 101 8 [1,0,0,3,0,5,4,0,0,6,7,2] [] Required := by
  refine collision 5 7 10 12 9 ?_
  decide +kernel

theorem step7171 : Forces 13 101 7 [1,0,0,3,0,5,4,0,0,6,0,2] [] Required := by
  refine splitGap ?_ step15588 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15589⟩, step15590⟩, True.intro⟩, step15591⟩, True.intro⟩, True.intro⟩, step15592⟩, step15593⟩, True.intro⟩, step15594⟩, True.intro⟩
  decide +kernel

theorem step15595 : Forces 13 101 8 [1,0,0,3,0,5,4,0,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x65964941c4a0c4472905962882),(1,p 0x6594c941c420c3c62904922082),(1,p 0x329a6420e34529038e1882)] ?_
  decide +kernel

theorem step15596 : Forces 13 101 8 [1,7,0,3,0,5,4,0,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step15597 : Forces 13 101 8 [1,0,7,3,0,5,4,0,0,0,6,2] [] Required := by
  refine priced 10000 [(288,p 0x32caa4a0e25062239481ca3122082),(481,p 0x32ca64a0e25061e314814a3122082),(289,p 0x19653250710830f18a4122082),(480,p 0x195d3250710830f18a4122082),(193,p 0x65344841c420c18a50e1882),(384,p 0xa5284210)] ?_
  decide +kernel

theorem step15598 : Forces 13 101 8 [1,0,0,3,7,5,4,0,0,0,6,2] [] Required := by
  refine priced 9999 [(110,p 0x32cb25a0e250612828941079a3082),(659,p 0x32cb24a0e250610828841069a3082),(660,p 0x194c842038a1082),(439,p 0x5d321080a1082),(55,p 0x25290a1082)] ?_
  decide +kernel

theorem step15599 : Forces 13 101 8 [1,0,0,3,0,5,4,7,0,0,6,2] [] Required := by
  refine priced 10004 [(417,p 0x32c98940c49c624c4c929089e3882),(104,p 0x32c98940c49c624c44829089a3082),(104,p 0x6494a448a1082),(729,p 0x5494a448a1082),(104,p 0xa52848a1082),(1042,p 0x294a0a1082)] ?_
  decide +kernel

theorem step15600 : Forces 13 101 8 [1,0,0,3,0,5,4,0,7,0,6,2] [] Required := by
  refine priced 10002 [(196,p 0x32629264c41c5a0c4c929079e3882),(196,p 0x32629254941c4a0c4472904922082),(981,p 0x3262924c941c420c3c62904922082)] ?_
  decide +kernel

theorem step15601 : Forces 13 101 8 [1,0,0,3,0,5,4,0,0,7,6,2] [] Required := by
  refine priced 10002 [(143,p 0x1964c41c5a0c4482907962882),(1214,p 0x194c941c420c3c72904922082),(286,p 0x1344841c420c2c529048a1082),(286,p 0x26890838529448a1082),(214,p 0x21080a1082)] ?_
  decide +kernel

theorem step7172 : Forces 13 101 7 [1,0,0,3,0,5,4,0,0,0,6,2] [] Required := by
  refine splitGap ?_ step15595 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15596⟩, step15597⟩, True.intro⟩, step15598⟩, True.intro⟩, True.intro⟩, step15599⟩, step15600⟩, step15601⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2874 : Forces 13 101 6 [1,0,0,3,0,5,4,0,0,0,0,2] [] Required := by
  refine splitGap ?_ step7165 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7166⟩, step7167⟩, True.intro⟩, step7168⟩, True.intro⟩, True.intro⟩, step7169⟩, step7170⟩, step7171⟩, step7172⟩, True.intro⟩
  decide +kernel

theorem step7173 : Forces 13 101 7 [1,0,0,3,0,0,4,5,0,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1965931281293934472905962882),(1,p 0x1965925281293913c62904922082),(1,p 0xcb2992940f34529038e1882)] ?_
  decide +kernel

theorem step35026 : Forces 13 101 9 [1,6,0,3,0,0,4,5,0,0,0,2] [8] Required := by
  refine priced 18 [(1,p 0xcb2c98940949c9a239482c518828c2),(1,p 0xcb2c92940949c89e314824418820c2),(1,p 0x6594c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step35027 : Forces 13 101 9 [1,6,8,3,0,0,4,5,0,0,0,2] [] Required := by
  refine priced 10 [(1,p 0x1965925281293913c52902946),(1,p 0x1965525281293913c52902946)] ?_
  decide +kernel

theorem step35028 : Forces 13 101 9 [1,6,0,3,8,0,4,5,0,0,0,2] [] Required := by
  refine priced 9 [(1,p 0x65964b4a0524e44831441882c518828c2)] ?_
  decide +kernel

theorem step35029 : Forces 13 101 9 [1,6,0,3,0,8,4,5,0,0,0,2] [] Required := by
  refine priced 10007 [(364,p 0x65964c4a0624e312626494844718838c2),(91,p 0x65964c4a0624e292622414834518828c2),(545,p 0x32caa4a5025271a294824418820c2),(1182,p 0x325294)] ?_
  decide +kernel

theorem step35030 : Forces 13 101 9 [1,6,0,3,0,0,4,5,8,0,0,2] [] Required := by
  refine priced 10003 [(201,p 0x659314918a40c51caa649483c618830c2),(482,p 0x659314918a40a51c9a239482c518828c2),(160,p 0x659314914a40a51c99e39482c418820c2),(322,p 0x1964a524896294824418820c2)] ?_
  decide +kernel

theorem step134594 : Forces 13 101 11 [1,6,0,3,0,0,4,5,0,8,0,2] [10] Required := by
  refine priced 18 [(1,p 0x64c5a8c98940949c9a239482c518828c2),(1,p 0x64c5a8c92940949c89e314824418820c2),(1,p 0x3262d44c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step134595 : Forces 13 101 11 [1,6,10,3,0,0,4,5,0,8,0,2] [] Required := by
  refine priced 10003 [(313,p 0x3262d454a4a0524e4d120a40c51852882942),(1041,p 0x64c5a8a94940949c89a2948),(104,p 0x64c5a8a94940949c8962948),(1042,p 0x3262d44c94a07962948)] ?_
  decide +kernel

theorem step134596 : Forces 13 101 11 [1,6,0,3,10,0,4,5,0,8,0,2] [] Required := by
  refine priced 9998 [(345,p 0x3262d464c4a0624e549314418834518828c2),(689,p 0x3262d45ca4a0524e44831439882c518828c2),(173,p 0xc5ac20c6)] ?_
  decide +kernel

theorem step134597 : Forces 13 101 11 [1,6,0,3,0,10,4,5,0,8,0,2] [] Required := by
  refine priced 10006 [(455,p 0x3262d464c4a0624e292622414834518828c2),(909,p 0x19316a2a4a5025271e314824418820c2)] ?_
  decide +kernel

theorem step134598 : Forces 13 101 11 [1,6,0,3,0,0,4,5,10,8,0,2] [] Required := by
  refine priced 18 [(1,p 0x19316a18b48c5a09a239482c518828c2),(1,p 0xc98b50c5a489e314824418820c2),(1,p 0x64c5a879a29481c318818c2)] ?_
  decide +kernel

theorem step210919 : Forces 13 101 12 [1,6,0,3,0,0,4,5,0,8,10,2] [11] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step210920 : Forces 13 101 12 [1,6,11,3,0,0,4,5,0,8,10,2] [] Required := by
  refine collision 1 4 9 12 20 ?_
  decide +kernel

theorem step210921 : Forces 13 101 12 [1,6,0,3,11,0,4,5,0,8,10,2] [] Required := by
  refine priced 10002 [(182,p 0x64c4a0624e549314418834518828c2),(909,p 0x64a4a0524e44831439882c518828c2),(364,p 0x318c)] ?_
  decide +kernel

theorem step210922 : Forces 13 101 12 [1,6,0,3,0,11,4,5,0,8,10,2] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step210923 : Forces 13 101 12 [1,6,0,3,0,0,4,5,11,8,10,2] [] Required := by
  refine collision 6 9 9 12 20 ?_
  decide +kernel

theorem step134599 : Forces 13 101 11 [1,6,0,3,0,0,4,5,0,8,10,2] [] Required := by
  refine splitGap ?_ step210919 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210920⟩, True.intro⟩, step210921⟩, step210922⟩, True.intro⟩, True.intro⟩, step210923⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74736 : Forces 13 101 10 [1,6,0,3,0,0,4,5,0,8,0,2] [] Required := by
  refine splitGap ?_ step134594 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step134595⟩, True.intro⟩, step134596⟩, step134597⟩, True.intro⟩, True.intro⟩, step134598⟩, True.intro⟩, step134599⟩, True.intro⟩
  decide +kernel

theorem step35031 : Forces 13 101 9 [1,6,0,3,0,0,4,5,0,8,0,2] [] Required := by
  refine advance 6 8 ?_ step74736
  decide +kernel

theorem step210924 : Forces 13 101 12 [1,6,0,3,0,0,4,5,0,0,8,2] [11] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step210925 : Forces 13 101 12 [1,6,11,3,0,0,4,5,0,0,8,2] [] Required := by
  refine priced 10000 [(476,p 0x65525281293913c62902946),(476,p 0x32a92940949c89a2948),(953,p 0x32a92940949c8962948),(476,p 0x32992940949c8962948),(476,p 0x174c94a07962948)] ?_
  decide +kernel

theorem step210926 : Forces 13 101 12 [1,6,0,3,11,0,4,5,0,0,8,2] [] Required := by
  refine priced 10003 [(526,p 0x1964c4a0524e4c8314418834518828c2),(527,p 0x1964a4a0524e44831439882c518828c2)] ?_
  decide +kernel

theorem step303491 : Forces 13 101 13 [1,6,0,3,0,11,4,5,0,0,8,2] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step303492 : Forces 13 101 13 [1,6,12,3,0,11,4,5,0,0,8,2] [] Required := by
  refine collision 2 4 5 7 15 ?_
  decide +kernel

theorem step303493 : Forces 13 101 13 [1,6,0,3,12,11,4,5,0,0,8,2] [] Required := by
  refine collision 3 5 5 7 15 ?_
  decide +kernel

theorem step303494 : Forces 13 101 13 [1,6,0,3,0,11,4,5,12,0,8,2] [] Required := by
  refine priced 9998 [(183,p 0xc98a48c520628e294626494844718838c2),(459,p 0xc98a48c520628e294622414834518828c2),(413,p 0x19294916294824418820c2)] ?_
  decide +kernel

theorem step303495 : Forces 13 101 13 [1,6,0,3,0,11,4,5,0,12,8,2] [] Required := by
  refine collision 5 8 9 11 20 ?_
  decide +kernel

theorem step210927 : Forces 13 101 12 [1,6,0,3,0,11,4,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step303491 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303492⟩, True.intro⟩, step303493⟩, True.intro⟩, True.intro⟩, True.intro⟩, step303494⟩, step303495⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step210928 : Forces 13 101 12 [1,6,0,3,0,0,4,5,11,0,8,2] [] Required := by
  refine priced 100 [(4,p 0x19314918a40c51caa2414834518828c2),(4,p 0x19314918a40a51c9a241482c518828c2),(1,p 0xc94a48a520896294824418820c2),(3,p 0xa528896294824418820c2)] ?_
  decide +kernel

theorem step303496 : Forces 13 101 13 [1,6,0,3,0,0,4,5,0,11,8,2] [12] Required := by
  refine priced 18 [(1,p 0xc98940949c9a239482c518828c2),(1,p 0xc92940949c89e314824418820c2),(1,p 0x4c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step303497 : Forces 13 101 13 [1,6,12,3,0,0,4,5,0,11,8,2] [] Required := by
  refine collision 1 4 9 12 21 ?_
  decide +kernel

theorem step377107 : Forces 13 101 14 [1,6,0,3,12,0,4,5,0,11,8,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e4c831439882c518828c2),(1,p 0x6494a04a4e447314318824418820c2),(1,p 0x1325281e318a1c318818c2)] ?_
  decide +kernel

theorem step377108 : Forces 13 101 14 [1,6,13,3,12,0,4,5,0,11,8,2] [] Required := by
  refine collision 1 3 9 11 19 ?_
  decide +kernel

theorem step377109 : Forces 13 101 14 [1,6,0,3,12,13,4,5,0,11,8,2] [] Required := by
  refine priced 10003 [(256,p 0xc98940b49c4a4c34518828c2),(513,p 0xc94940a49c4a4c34518828c2),(257,p 0xc94940a49c4a4c2c518828c2)] ?_
  decide +kernel

theorem step377110 : Forces 13 101 14 [1,6,0,3,12,0,4,5,13,11,8,2] [] Required := by
  refine priced 11 [(1,p 0x4c831439882c518828c2),(2,p 0x631818c6)] ?_
  decide +kernel

theorem step303498 : Forces 13 101 13 [1,6,0,3,12,0,4,5,0,11,8,2] [] Required := by
  refine splitGap ?_ step377107 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step377108⟩, True.intro⟩, True.intro⟩, step377109⟩, True.intro⟩, True.intro⟩, step377110⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step303499 : Forces 13 101 13 [1,6,0,3,0,12,4,5,0,11,8,2] [] Required := by
  refine collision 5 8 9 12 21 ?_
  decide +kernel

theorem step303500 : Forces 13 101 13 [1,6,0,3,0,0,4,5,12,11,8,2] [] Required := by
  refine collision 6 9 9 12 21 ?_
  decide +kernel

theorem step210929 : Forces 13 101 12 [1,6,0,3,0,0,4,5,0,11,8,2] [] Required := by
  refine splitGap ?_ step303496 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step303497⟩, True.intro⟩, step303498⟩, step303499⟩, True.intro⟩, True.intro⟩, step303500⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step134600 : Forces 13 101 11 [1,6,0,3,0,0,4,5,0,0,8,2] [] Required := by
  refine splitGap ?_ step210924 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step210925⟩, True.intro⟩, step210926⟩, step210927⟩, True.intro⟩, True.intro⟩, step210928⟩, step210929⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step74737 : Forces 13 101 10 [1,6,0,3,0,0,4,5,0,0,8,2] [] Required := by
  refine advance 10 12 ?_ step134600
  decide +kernel

theorem step35032 : Forces 13 101 9 [1,6,0,3,0,0,4,5,0,0,8,2] [] Required := by
  refine advance 6 8 ?_ step74737
  decide +kernel

theorem step15602 : Forces 13 101 8 [1,6,0,3,0,0,4,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step35026 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step35027⟩, True.intro⟩, step35028⟩, step35029⟩, True.intro⟩, True.intro⟩, step35030⟩, step35031⟩, step35032⟩, True.intro⟩
  decide +kernel

theorem step7174 : Forces 13 101 7 [1,6,0,3,0,0,4,5,0,0,0,2] [] Required := by
  refine advance 0 2 ?_ step15602
  decide +kernel

theorem step7175 : Forces 13 101 7 [1,0,6,3,0,0,4,5,0,0,0,2] [] Required := by
  refine collision 2 4 6 8 9 ?_
  decide +kernel

theorem step7176 : Forces 13 101 7 [1,0,0,3,6,0,4,5,0,0,0,2] [] Required := by
  refine collision 3 5 6 8 9 ?_
  decide +kernel

theorem step7177 : Forces 13 101 7 [1,0,0,3,0,6,4,5,0,0,0,2] [] Required := by
  refine priced 9999 [(200,p 0xcb2c98940c49c624c4c92908a24082),(400,p 0xcb2c98940a49c524c4482906922082),(533,p 0x6594c94a04a4e3452904922082),(800,p 0x19294a0a1082)] ?_
  decide +kernel

theorem step7178 : Forces 13 101 7 [1,0,0,3,0,0,4,5,6,0,0,2] [] Required := by
  refine priced 9999 [(223,p 0xcb26292314818a3994c929089e3882),(525,p 0xcb26292314818a3934472905962882),(39,p 0x32b94a4932c52904922082),(66,p 0x32b94a48f2c52904922082),(39,p 0xc94a50f2c52904922082),(840,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step15603 : Forces 13 101 8 [1,0,0,3,0,0,4,5,0,6,0,2] [7] Required := by
  refine priced 18 [(1,p 0xc98b51931281293934472905962882),(1,p 0xc98b51925281293913c62904922082),(1,p 0x64c5a8992940f34529038e1882)] ?_
  decide +kernel

theorem step15604 : Forces 13 101 8 [1,7,0,3,0,0,4,5,0,6,0,2] [] Required := by
  refine priced 10004 [(233,p 0x64c5a8c98940c49caa241483c518828c2),(232,p 0x64c5a8c98940b49c9a2414834518828c2),(233,p 0x64c5a8c98940a49c9a2414834518828c2),(465,p 0x3262d45494a089a294824418820c2),(1860,p 0x5ad6)] ?_
  decide +kernel

theorem step15605 : Forces 13 101 8 [1,0,7,3,0,0,4,5,0,6,0,2] [] Required := by
  refine priced 10002 [(189,p 0x64c5a8c98940c49cca241481ca3162882),(283,p 0x64c5a8c98940c49c8a239481ca3162882),(94,p 0x64c5a8c94940a49c89a294814a3122082),(943,p 0x3262d45494a089a294814a3122082),(189,p 0x64b5a8318c)] ?_
  decide +kernel

theorem step15606 : Forces 13 101 8 [1,0,0,3,7,0,4,5,0,6,0,2] [] Required := by
  refine priced 50 [(2,p 0x64c5a8c98940c49c99062883106962882),(1,p 0x64c5a8c94940a49c89062883106962882),(2,p 0x64c5a8c94940a49c89062883105962882),(1,p 0x64c5a848a1082),(4,p 0x316b0a1082)] ?_
  decide +kernel

theorem step15607 : Forces 13 101 8 [1,0,0,3,0,7,4,5,0,6,0,2] [] Required := by
  refine priced 10003 [(676,p 0x64c5a8c98940b49c524c4482907962882),(405,p 0x19316a2a4a503452904922082),(68,p 0x64c5a848a1082),(1013,p 0x316b0a1082)] ?_
  decide +kernel

theorem step15608 : Forces 13 101 8 [1,0,0,3,0,0,4,5,7,6,0,2] [] Required := by
  refine priced 18 [(1,p 0x3262d4316918b4134472905962882),(1,p 0x19316a18b4913c62904922082),(1,p 0xc98b50f34529038e1882)] ?_
  decide +kernel

theorem step15609 : Forces 13 101 8 [1,0,0,3,0,0,4,5,0,6,7,2] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step7179 : Forces 13 101 7 [1,0,0,3,0,0,4,5,0,6,0,2] [] Required := by
  refine splitGap ?_ step15603 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15604⟩, step15605⟩, True.intro⟩, step15606⟩, step15607⟩, True.intro⟩, True.intro⟩, step15608⟩, True.intro⟩, step15609⟩, True.intro⟩
  decide +kernel

theorem step15610 : Forces 13 101 8 [1,0,0,3,0,0,4,5,0,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x65931281293934472905962882),(1,p 0x65925281293913c62904922082),(1,p 0x32992940f34529038e1882)] ?_
  decide +kernel

theorem step15611 : Forces 13 101 8 [1,7,0,3,0,0,4,5,0,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step15612 : Forces 13 101 8 [1,0,7,3,0,0,4,5,0,0,6,2] [] Required := by
  refine priced 10007 [(455,p 0x32c98940c49caa2414820a31a3082),(909,p 0x32a92940949c896294814a3122082)] ?_
  decide +kernel

theorem step15613 : Forces 13 101 8 [1,0,0,3,7,0,4,5,0,0,6,2] [] Required := by
  refine priced 10003 [(57,p 0x32c98940c49c99262883106962882),(227,p 0x32c98940b49c89062883106962882),(511,p 0x32c98940949c89062883106962882),(228,p 0x32c98940949c89062873105962882),(57,p 0xc92948d18c50a1082),(170,p 0xa1082)] ?_
  decide +kernel

theorem step15614 : Forces 13 101 8 [1,0,0,3,0,7,4,5,0,0,6,2] [] Required := by
  refine priced 10004 [(417,p 0x32c98940c49c624c4c929089e3882),(104,p 0x32c98940c49c624c44829089a3082),(104,p 0x6494a448a1082),(729,p 0x5494a448a1082),(104,p 0xa52848a1082),(1042,p 0x294a0a1082)] ?_
  decide +kernel

theorem step15615 : Forces 13 101 8 [1,0,0,3,0,0,4,5,7,0,6,2] [] Required := by
  refine priced 10002 [(556,p 0x326292314814a3934472906962882),(555,p 0x19314916a4133c62905922082),(556,p 0x34529438a1082)] ?_
  decide +kernel

theorem step15616 : Forces 13 101 8 [1,0,0,3,0,0,4,5,0,7,6,2] [] Required := by
  refine priced 10004 [(732,p 0x1931281893934482907962882),(244,p 0x1294912c52904922082),(244,p 0x12948731848a1082),(1097,p 0xa1082)] ?_
  decide +kernel

theorem step7180 : Forces 13 101 7 [1,0,0,3,0,0,4,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step15610 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15611⟩, step15612⟩, True.intro⟩, step15613⟩, step15614⟩, True.intro⟩, True.intro⟩, step15615⟩, step15616⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2875 : Forces 13 101 6 [1,0,0,3,0,0,4,5,0,0,0,2] [] Required := by
  refine splitGap ?_ step7173 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7174⟩, step7175⟩, True.intro⟩, step7176⟩, step7177⟩, True.intro⟩, True.intro⟩, step7178⟩, step7179⟩, step7180⟩, True.intro⟩
  decide +kernel

theorem step7181 : Forces 13 101 7 [1,0,0,3,0,0,4,0,5,0,0,2] [6] Required := by
  refine priced 18 [(1,p 0x1964c524c9283934472905962882),(1,p 0x1964c52499283913c62904922082),(1,p 0x64c528990838f34529038e1882)] ?_
  decide +kernel

theorem step7182 : Forces 13 101 7 [1,6,0,3,0,0,4,0,5,0,0,2] [] Required := by
  refine priced 10000 [(833,p 0xcb2629254a41c99e39482c518828c2),(417,p 0xcb2629254a41c99e394824418820c2),(2500,p 0x5ad6)] ?_
  decide +kernel

theorem step7183 : Forces 13 101 7 [1,0,6,3,0,0,4,0,5,0,0,2] [] Required := by
  refine priced 10003 [(152,p 0xcb2629264a41c99e39481ca3162882),(303,p 0xcb2629254941c99e314814a3162882),(606,p 0xcb2629254941c99e314814a3122082),(303,p 0xcb262924c941c89e314814a3122082),(151,p 0xcaa52924c941c796294814a3122082)] ?_
  decide +kernel

theorem step7184 : Forces 13 101 7 [1,0,0,3,6,0,4,0,5,0,0,2] [] Required := by
  refine priced 10000 [(370,p 0xcb2629264c41c99262893107962882),(371,p 0xcb2629254941c88e62873105962882),(370,p 0xcb2629254941c78e62873105922082),(185,p 0x65529490a1082),(741,p 0x316b0a1082)] ?_
  decide +kernel

theorem step7185 : Forces 13 101 7 [1,0,0,3,0,6,4,0,5,0,0,2] [] Required := by
  refine priced 9998 [(164,p 0xcb2629254941c4a0c44729079a3082),(984,p 0xcb2629254941c4a0c3c72904922082),(163,p 0xcb262924c941c4a0c3c72904922082),(164,p 0xcb262924c941c420c3c62904922082)] ?_
  decide +kernel

theorem step7186 : Forces 13 101 7 [1,0,0,3,0,0,4,6,5,0,0,2] [] Required := by
  refine priced 9999 [(223,p 0xcb26292314818a3994c929089e3882),(525,p 0xcb26292314818a3934472905962882),(39,p 0x32b94a4932c52904922082),(66,p 0x32b94a48f2c52904922082),(39,p 0xc94a50f2c52904922082),(840,p 0xc5ac38a1082)] ?_
  decide +kernel

theorem step7187 : Forces 13 101 7 [1,0,0,3,0,0,4,0,5,6,0,2] [] Required := by
  refine priced 9999 [(497,p 0xc98b50c5a4c9883933c72905962882),(124,p 0xc98b50c5a4a9283913c72905922082),(559,p 0xc98b50c5a4a92838f3c72905922082),(124,p 0xc98b50c5a4992838f3c62904922082),(62,p 0x325ad43cb14a40a1082)] ?_
  decide +kernel

theorem step15617 : Forces 13 101 8 [1,0,0,3,0,0,4,0,5,0,6,2] [7] Required := by
  refine priced 18 [(1,p 0x64c524c9283934472905962882),(1,p 0x64c52499283913c62904922082),(1,p 0xc528990838f34529038e1882)] ?_
  decide +kernel

theorem step15618 : Forces 13 101 8 [1,7,0,3,0,0,4,0,5,0,6,2] [] Required := by
  refine collision 0 2 10 12 8 ?_
  decide +kernel

theorem step15619 : Forces 13 101 8 [1,0,7,3,0,0,4,0,5,0,6,2] [] Required := by
  refine priced 10002 [(231,p 0x32629264941c99e394818a3162882),(77,p 0x32629264941c99e314818a3162882),(230,p 0x3262925c941c99e314818a3162882),(308,p 0x32629254941c99e314814a3122082),(231,p 0x3262924c941c99e314814a3122082),(308,p 0x3262924c941c89a314814a3122082),(153,p 0x12840d14a50e1882)] ?_
  decide +kernel

theorem step15620 : Forces 13 101 8 [1,0,0,3,7,0,4,0,5,0,6,2] [] Required := by
  refine priced 10000 [(186,p 0x32629264c41ca9262893107962882),(373,p 0x32629264941c99062873105962882),(124,p 0x32629254941c88e62873105962882),(373,p 0x32629254941c78e62873105922082),(124,p 0x3262924c941c78e62873105922082),(777,p 0xa1082)] ?_
  decide +kernel

theorem step15621 : Forces 13 101 8 [1,0,0,3,0,7,4,0,5,0,6,2] [] Required := by
  refine priced 10002 [(294,p 0x32629254941c4a0c3c72906962882),(882,p 0x32629254941c4a0c3c72904922082),(295,p 0x3262924c941c4a0c3c72904922082)] ?_
  decide +kernel

theorem step15622 : Forces 13 101 8 [1,0,0,3,0,0,4,7,5,0,6,2] [] Required := by
  refine priced 10002 [(556,p 0x326292314814a3934472906962882),(555,p 0x19314916a4133c62905922082),(556,p 0x34529438a1082)] ?_
  decide +kernel

theorem step15623 : Forces 13 101 8 [1,0,0,3,0,0,4,0,5,7,6,2] [] Required := by
  refine priced 4 [(2,p 0x890838f2c529048a1082)] ?_
  decide +kernel

theorem step7188 : Forces 13 101 7 [1,0,0,3,0,0,4,0,5,0,6,2] [] Required := by
  refine splitGap ?_ step15617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step15618⟩, step15619⟩, True.intro⟩, step15620⟩, step15621⟩, True.intro⟩, step15622⟩, True.intro⟩, step15623⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step2876 : Forces 13 101 6 [1,0,0,3,0,0,4,0,5,0,0,2] [] Required := by
  refine splitGap ?_ step7181 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step7182⟩, step7183⟩, True.intro⟩, step7184⟩, step7185⟩, True.intro⟩, step7186⟩, True.intro⟩, step7187⟩, step7188⟩, True.intro⟩
  decide +kernel

end Pure13L101
