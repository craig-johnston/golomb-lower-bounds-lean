import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step9946 : Forces 13 101 7 [2,0,5,0,0,1,0,0,0,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f1483162882),(1,p 0xcb29a641cc3cd1083122082),(1,p 0x329a688e730d14840e1882)] ?_
  decide +kernel

theorem step9947 : Forces 13 101 7 [2,6,5,0,0,1,0,0,0,0,4,3] [] Required := by
  refine priced 4 [(1,p 0x194d33c73986922106),(1,p 0x154d33c73986922106)] ?_
  decide +kernel

theorem step9948 : Forces 13 101 7 [2,0,5,6,0,1,0,0,0,0,4,3] [] Required := by
  refine priced 10002 [(238,p 0x6595d324e622394818a3122082),(714,p 0x65955324e61e314818a3122082),(715,p 0x32aa6890730d18a4122082)] ?_
  decide +kernel

theorem step9949 : Forces 13 101 7 [2,0,5,0,6,1,0,0,0,0,4,3] [] Required := by
  refine collision 4 6 10 12 7 ?_
  decide +kernel

theorem step9950 : Forces 13 101 7 [2,0,5,0,0,1,6,0,0,0,4,3] [] Required := by
  refine collision 5 7 10 12 7 ?_
  decide +kernel

theorem step9951 : Forces 13 101 7 [2,0,5,0,0,1,0,6,0,0,4,3] [] Required := by
  refine priced 10001 [(278,p 0x65931282649cc44d18831a3082),(555,p 0x65931282649cc44d1883162082),(834,p 0x65325282241cc34910830e1882)] ?_
  decide +kernel

theorem step48722 : Forces 13 101 9 [2,0,5,0,0,1,0,0,6,0,4,3] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f1483162882),(1,p 0x64c5249a641cc3cd1083122082),(1,p 0x314a2688e730d14840e1882)] ?_
  decide +kernel

theorem step99334 : Forces 13 101 10 [2,8,5,0,0,1,0,0,6,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step99335 : Forces 13 101 10 [2,8,5,9,0,1,0,0,6,0,4,3] [] Required := by
  refine priced 10000 [(154,p 0x1931493299273111ca40c51862883142),(461,p 0x64c524ba649cc4462903146),(616,p 0x3262924d320e61e3148),(615,p 0x16a5133c7398314a)] ?_
  decide +kernel

theorem step99336 : Forces 13 101 10 [2,8,5,0,9,1,0,0,6,0,4,3] [] Required := by
  refine collision 0 2 4 6 10 ?_
  decide +kernel

theorem step99337 : Forces 13 101 10 [2,8,5,0,0,1,9,0,6,0,4,3] [] Required := by
  refine collision 0 2 5 7 10 ?_
  decide +kernel

theorem step99338 : Forces 13 101 10 [2,8,5,0,0,1,0,9,6,0,4,3] [] Required := by
  refine collision 0 3 7 9 15 ?_
  decide +kernel

theorem step99339 : Forces 13 101 10 [2,8,5,0,0,1,0,0,6,9,4,3] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step48723 : Forces 13 101 9 [2,8,5,0,0,1,0,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step99334 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step99335⟩, step99336⟩, True.intro⟩, step99337⟩, step99338⟩, True.intro⟩, step99339⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48724 : Forces 13 101 9 [2,0,5,8,0,1,0,0,6,0,4,3] [] Required := by
  refine priced 10002 [(1250,p 0x32629255324e61e314818a3122082),(313,p 0x3252924d11ce61a294814a3122082),(312,p 0x44739c1884)] ?_
  decide +kernel

theorem step48725 : Forces 13 101 9 [2,0,5,0,8,1,0,0,6,0,4,3] [] Required := by
  refine priced 10002 [(364,p 0x32629265528e612728f1c831a3082),(60,p 0x32629265324e612728f18831a3082),(243,p 0x32629265324e610728d1883122082),(545,p 0x3262924d120e60e728d10830e1882),(2121,p 0x1084)] ?_
  decide +kernel

theorem step48726 : Forces 13 101 9 [2,0,5,0,0,1,8,0,6,0,4,3] [] Required := by
  refine priced 10000 [(156,p 0x32629254941c4a0c44d1883122082),(938,p 0x32629254941c4a0c3cd1883122082),(156,p 0x3262924c941c4a0c3cb1483122082),(156,p 0x3262924c941c420c3c910830e1882),(469,p 0xa528421018a50e1882)] ?_
  decide +kernel

theorem step48727 : Forces 13 101 9 [2,0,5,0,0,1,0,8,6,0,4,3] [] Required := by
  refine priced 10002 [(86,p 0x32629231482649cc4d11c831a3082),(948,p 0x32629231482649cc44d1883122082),(87,p 0x3262922d482649cc44d1883122082),(172,p 0x2241cc34910830e1882)] ?_
  decide +kernel

theorem step48728 : Forces 13 101 9 [2,0,5,0,0,1,0,0,6,8,4,3] [] Required := by
  refine priced 9997 [(45,p 0xcae59cc4d11c831a3082),(128,p 0xcae59cc45118831a3082),(45,p 0xcaa51cc44f18831a3082),(21,p 0xca241cc44f1883122082),(12,p 0xca241cc44d1083122082),(145,p 0xca241cc3cd1083122082),(762,p 0xaa241cc3cd1083122082),(21,p 0xaa241cc3cd10830e1882),(157,p 0x2a890730f18840e1882),(20,p 0x26890730f18840e1882),(140,p 0x22890730f18840e1882),(66,p 0x22890730d10840e1882),(140,p 0x2278e730d10840e1882)] ?_
  decide +kernel

theorem step21372 : Forces 13 101 8 [2,0,5,0,0,1,0,0,6,0,4,3] [] Required := by
  refine splitGap ?_ step48722 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step48723⟩, True.intro⟩, step48724⟩, step48725⟩, True.intro⟩, step48726⟩, step48727⟩, True.intro⟩, step48728⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9952 : Forces 13 101 7 [2,0,5,0,0,1,0,0,6,0,4,3] [] Required := by
  refine advance 10 12 ?_ step21372
  decide +kernel

theorem step9953 : Forces 13 101 7 [2,0,5,0,0,1,0,0,0,6,4,3] [] Required := by
  refine priced 10000 [(109,p 0x32ca649cc44d1883122082),(157,p 0x32ca641cc3cd1883122082),(421,p 0x32ca241cc3cd1883122082),(157,p 0x329a241cc3cd1083122082),(125,p 0x329a241cc3cd10830e1882),(484,p 0x2a9a241cc3cd10830e1882),(16,p 0x2a9a241cc34910830e1882),(484,p 0x2a8a241cc34910830e1882),(125,p 0xaa278e730d10840e1882)] ?_
  decide +kernel

theorem step3950 : Forces 13 101 6 [2,0,5,0,0,1,0,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step9946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9947⟩, True.intro⟩, step9948⟩, step9949⟩, True.intro⟩, step9950⟩, step9951⟩, step9952⟩, step9953⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9954 : Forces 13 101 7 [2,0,0,5,0,1,0,0,0,0,4,3] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc4472905962882),(1,p 0xcb29a641cc3c62904922082),(1,p 0xca69a239cc34529038e1882)] ?_
  decide +kernel

theorem step99340 : Forces 13 101 10 [2,6,0,5,0,1,0,0,0,0,4,3] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step99341 : Forces 13 101 10 [2,6,9,5,0,1,0,0,0,0,4,3] [] Required := by
  refine priced 10000 [(256,p 0x32cb2992730f1ca40c51862883142),(770,p 0x6594d320e61e3148),(1025,p 0x6534d11ce61a2948),(770,p 0x264210)] ?_
  decide +kernel

theorem step99342 : Forces 13 101 10 [2,6,0,5,9,1,0,0,0,0,4,3] [] Required := by
  refine priced 10000 [(789,p 0x32cb2992730839441c834618828c2),(264,p 0x32ca6890730739439c824418818c2),(263,p 0xca689e39cc)] ?_
  decide +kernel

theorem step99343 : Forces 13 101 10 [2,6,0,5,0,1,9,0,0,0,4,3] [] Required := by
  refine priced 10002 [(1111,p 0x32ca64a0e25061e394824418820c2),(556,p 0x32ba6420e21061e394824418820c2),(555,p 0xa5284210),(556,p 0x4210)] ?_
  decide +kernel

theorem step165398 : Forces 13 101 11 [2,6,0,5,0,1,0,9,0,0,4,3] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step165399 : Forces 13 101 11 [2,6,10,5,0,1,0,9,0,0,4,3] [] Required := by
  refine priced 10001 [(769,p 0x32b92941120e61e3148),(769,p 0x32b92941120e61a3148),(770,p 0x32992941120e61a3148)] ?_
  decide +kernel

theorem step165400 : Forces 13 101 11 [2,6,0,5,10,1,0,9,0,0,4,3] [] Required := by
  refine priced 9997 [(568,p 0x1964c4a0a94730939441c834618830c2),(227,p 0x1964c4a0992730839439c834618830c2),(114,p 0xcaa4a5044839839ca24318818c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step348720 : Forces 13 101 13 [2,6,0,5,0,1,10,9,0,0,4,3] [12] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step348721 : Forces 13 101 13 [2,6,12,5,0,1,10,9,0,0,4,3] [] Required := by
  refine collision 0 3 5 8 20 ?_
  decide +kernel

theorem step348722 : Forces 13 101 13 [2,6,0,5,12,1,10,9,0,0,4,3] [] Required := by
  refine priced 10006 [(417,p 0xcb2625031271893094944a483c718838c2),(625,p 0x195494a04a4e24418820c2)] ?_
  decide +kernel

theorem step348723 : Forces 13 101 13 [2,6,0,5,0,1,10,9,12,0,4,3] [] Required := by
  refine priced 6 [(1,p 0x1931491e394824418820c2)] ?_
  decide +kernel

theorem step348724 : Forces 13 101 13 [2,6,0,5,0,1,10,9,0,12,4,3] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step252673 : Forces 13 101 12 [2,6,0,5,0,1,10,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step348720 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348721⟩, True.intro⟩, step348722⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348723⟩, step348724⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165401 : Forces 13 101 11 [2,6,0,5,0,1,10,9,0,0,4,3] [] Required := by
  refine advance 5 7 ?_ step252673
  decide +kernel

theorem step252674 : Forces 13 101 12 [2,6,0,5,0,1,0,9,10,0,4,3] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62239482c518828c2),(1,p 0xc98a49320e61e314824418820c2),(1,p 0x18a5111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252675 : Forces 13 101 12 [2,6,11,5,0,1,0,9,10,0,4,3] [] Required := by
  refine collision 0 3 7 9 19 ?_
  decide +kernel

theorem step252676 : Forces 13 101 12 [2,6,0,5,11,1,0,9,10,0,4,3] [] Required := by
  refine priced 9997 [(625,p 0xc98a48c520a94730939441c834618830c2),(208,p 0xc98a48c520992730839439c834618830c2),(1250,p 0x5294)] ?_
  decide +kernel

theorem step252677 : Forces 13 101 12 [2,6,0,5,0,1,11,9,10,0,4,3] [] Required := by
  refine priced 13 [(1,p 0x32629229481e39482c418820c2),(1,p 0x1931491e394824418820c2)] ?_
  decide +kernel

theorem step252678 : Forces 13 101 12 [2,6,0,5,0,1,0,9,10,11,4,3] [] Required := by
  refine priced 10002 [(714,p 0x1324e622394834418820c2),(715,p 0x1120e61e314824418820c2)] ?_
  decide +kernel

theorem step165402 : Forces 13 101 11 [2,6,0,5,0,1,0,9,10,0,4,3] [] Required := by
  refine splitGap ?_ step252674 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252675⟩, True.intro⟩, step252676⟩, True.intro⟩, step252677⟩, True.intro⟩, True.intro⟩, step252678⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252679 : Forces 13 101 12 [2,6,0,5,0,1,0,9,0,10,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252680 : Forces 13 101 12 [2,6,11,5,0,1,0,9,0,10,4,3] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step252681 : Forces 13 101 12 [2,6,0,5,11,1,0,9,0,10,4,3] [] Required := by
  refine collision 3 6 9 12 17 ?_
  decide +kernel

theorem step403715 : Forces 13 101 14 [2,6,0,5,0,1,11,9,0,10,4,3] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403716 : Forces 13 101 14 [2,6,13,5,0,1,11,9,0,10,4,3] [] Required := by
  refine collision 0 3 5 8 21 ?_
  decide +kernel

theorem step403717 : Forces 13 101 14 [2,6,0,5,13,1,11,9,0,10,4,3] [] Required := by
  refine collision 4 6 9 11 14 ?_
  decide +kernel

theorem step403718 : Forces 13 101 14 [2,6,0,5,0,1,11,9,13,10,4,3] [] Required := by
  refine priced 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] ?_
  decide +kernel

theorem step348725 : Forces 13 101 13 [2,6,0,5,0,1,11,9,0,10,4,3] [] Required := by
  refine splitGap ?_ step403715 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403716⟩, True.intro⟩, step403717⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403718⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step252682 : Forces 13 101 12 [2,6,0,5,0,1,11,9,0,10,4,3] [] Required := by
  refine advance 5 7 ?_ step348725
  decide +kernel

theorem step252683 : Forces 13 101 12 [2,6,0,5,0,1,0,9,11,10,4,3] [] Required := by
  refine priced 10002 [(714,p 0x1324e622394834418820c2),(715,p 0x1120e61e314824418820c2)] ?_
  decide +kernel

theorem step165403 : Forces 13 101 11 [2,6,0,5,0,1,0,9,0,10,4,3] [] Required := by
  refine splitGap ?_ step252679 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252680⟩, True.intro⟩, step252681⟩, True.intro⟩, step252682⟩, True.intro⟩, step252683⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99344 : Forces 13 101 10 [2,6,0,5,0,1,0,9,0,0,4,3] [] Required := by
  refine splitGap ?_ step165398 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165399⟩, True.intro⟩, step165400⟩, True.intro⟩, step165401⟩, True.intro⟩, step165402⟩, step165403⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99345 : Forces 13 101 10 [2,6,0,5,0,1,0,0,9,0,4,3] [] Required := by
  refine priced 8 [(1,p 0x3262925d324e61e394834418820c2)] ?_
  decide +kernel

theorem step165404 : Forces 13 101 11 [2,6,0,5,0,1,0,0,0,9,4,3] [10] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step165405 : Forces 13 101 11 [2,6,10,5,0,1,0,0,0,9,4,3] [] Required := by
  refine collision 1 3 9 12 16 ?_
  decide +kernel

theorem step165406 : Forces 13 101 11 [2,6,0,5,10,1,0,0,0,9,4,3] [] Required := by
  refine collision 3 6 9 12 16 ?_
  decide +kernel

theorem step165407 : Forces 13 101 11 [2,6,0,5,0,1,10,0,0,9,4,3] [] Required := by
  refine priced 10004 [(182,p 0xcb2620e31062641483c618830c2),(545,p 0xca64a0e21061e394824418820c2),(182,p 0xca6420e21061e394824418820c2),(546,p 0xca6420e21061e314824418820c2),(1090,p 0x4210)] ?_
  decide +kernel

theorem step252684 : Forces 13 101 12 [2,6,0,5,0,1,0,10,0,9,4,3] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252685 : Forces 13 101 12 [2,6,11,5,0,1,0,10,0,9,4,3] [] Required := by
  refine collision 2 4 9 12 16 ?_
  decide +kernel

theorem step252686 : Forces 13 101 12 [2,6,0,5,11,1,0,10,0,9,4,3] [] Required := by
  refine collision 3 5 9 12 16 ?_
  decide +kernel

theorem step431992 : Forces 13 101 15 [2,6,0,5,0,1,11,10,0,9,4,3] [14] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step431993 : Forces 13 101 15 [2,6,14,5,0,1,11,10,0,9,4,3] [] Required := by
  refine collision 0 3 5 8 22 ?_
  decide +kernel

theorem step431994 : Forces 13 101 15 [2,6,0,5,14,1,11,10,0,9,4,3] [] Required := by
  refine priced 10002 [(1667,p 0x324a5024418820c2),(1666,p 0x4a52)] ?_
  decide +kernel

theorem step444477 : Forces 13 101 16 [2,6,0,5,0,1,11,10,14,9,4,3] [15] Required := by
  refine priced 18 [(1,p 0x2239482c518828c2),(1,p 0x1e314824418820c2),(1,p 0x1a29481c318818c2)] ?_
  decide +kernel

theorem step444478 : Forces 13 101 16 [2,6,15,5,0,1,11,10,14,9,4,3] [] Required := by
  refine collision 0 3 8 10 23 ?_
  decide +kernel

theorem step444479 : Forces 13 101 16 [2,6,0,5,15,1,11,10,14,9,4,3] [] Required := by
  refine collision 4 6 9 12 16 ?_
  decide +kernel

theorem step431995 : Forces 13 101 15 [2,6,0,5,0,1,11,10,14,9,4,3] [] Required := by
  refine splitGap ?_ step444477 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step444478⟩, True.intro⟩, step444479⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step403719 : Forces 13 101 14 [2,6,0,5,0,1,11,10,0,9,4,3] [] Required := by
  refine splitGap ?_ step431992 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step431993⟩, True.intro⟩, step431994⟩, True.intro⟩, True.intro⟩, True.intro⟩, step431995⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step348726 : Forces 13 101 13 [2,6,0,5,0,1,11,10,0,9,4,3] [] Required := by
  refine advance 9 11 ?_ step403719
  decide +kernel

theorem step252687 : Forces 13 101 12 [2,6,0,5,0,1,11,10,0,9,4,3] [] Required := by
  refine advance 5 7 ?_ step348726
  decide +kernel

theorem step252688 : Forces 13 101 12 [2,6,0,5,0,1,0,10,11,9,4,3] [] Required := by
  refine priced 10002 [(714,p 0x1324e622394834418820c2),(715,p 0x1120e61e314824418820c2)] ?_
  decide +kernel

theorem step165408 : Forces 13 101 11 [2,6,0,5,0,1,0,10,0,9,4,3] [] Required := by
  refine splitGap ?_ step252684 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252685⟩, True.intro⟩, step252686⟩, True.intro⟩, step252687⟩, True.intro⟩, step252688⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step165409 : Forces 13 101 11 [2,6,0,5,0,1,0,0,10,9,4,3] [] Required := by
  refine priced 10 [(1,p 0x55120e61e314824418820c2),(1,p 0x55120e61e314824318818c2)] ?_
  decide +kernel

theorem step99346 : Forces 13 101 10 [2,6,0,5,0,1,0,0,0,9,4,3] [] Required := by
  refine splitGap ?_ step165404 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step165405⟩, True.intro⟩, step165406⟩, True.intro⟩, step165407⟩, step165408⟩, step165409⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48729 : Forces 13 101 9 [2,6,0,5,0,1,0,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step99340 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99341⟩, True.intro⟩, step99342⟩, True.intro⟩, step99343⟩, step99344⟩, step99345⟩, step99346⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21373 : Forces 13 101 8 [2,6,0,5,0,1,0,0,0,0,4,3] [] Required := by
  refine advance 0 2 ?_ step48729
  decide +kernel

theorem step9955 : Forces 13 101 7 [2,6,0,5,0,1,0,0,0,0,4,3] [] Required := by
  refine advance 10 12 ?_ step21373
  decide +kernel

theorem step9956 : Forces 13 101 7 [2,0,6,5,0,1,0,0,0,0,4,3] [] Required := by
  refine priced 10002 [(238,p 0x6595d324e622394818a3122082),(714,p 0x65955324e61e314818a3122082),(715,p 0x32aa6890730d18a4122082)] ?_
  decide +kernel

theorem step9957 : Forces 13 101 7 [2,0,0,5,6,1,0,0,0,0,4,3] [] Required := by
  refine collision 4 6 10 12 7 ?_
  decide +kernel

theorem step9958 : Forces 13 101 7 [2,0,0,5,0,1,6,0,0,0,4,3] [] Required := by
  refine collision 5 7 10 12 7 ?_
  decide +kernel

theorem step9959 : Forces 13 101 7 [2,0,0,5,0,1,0,6,0,0,4,3] [] Required := by
  refine priced 10001 [(278,p 0x65931282649cc4482906922082),(555,p 0x65931282649cc4472906922082),(556,p 0x65525282241cc3462904922082),(278,p 0x294a0a1082),(1111,p 0x1084)] ?_
  decide +kernel

theorem step9960 : Forces 13 101 7 [2,0,0,5,0,1,0,0,6,0,4,3] [] Required := by
  refine priced 80 [(1,p 0x64c524ca649cc3c729069a2882),(5,p 0x64c524ca649cc3c72906922082),(1,p 0x64c524ba649cc3c72906922082),(3,p 0x64c5249a649cc3c72905922082),(17,p 0x1084)] ?_
  decide +kernel

theorem step9961 : Forces 13 101 7 [2,0,0,5,0,1,0,0,0,6,4,3] [] Required := by
  refine priced 10000 [(345,p 0x32ca649cc4472906922082),(1034,p 0x32aa241cc3c62904922082),(345,p 0x268a241cc3c629048e1082),(345,p 0x21080a1082)] ?_
  decide +kernel

theorem step3951 : Forces 13 101 6 [2,0,0,5,0,1,0,0,0,0,4,3] [] Required := by
  refine splitGap ?_ step9954 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9955⟩, step9956⟩, True.intro⟩, step9957⟩, True.intro⟩, step9958⟩, step9959⟩, step9960⟩, step9961⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3952 : Forces 13 101 6 [2,0,0,0,5,1,0,0,0,0,4,3] [] Required := by
  refine priced 10001 [(587,p 0xcb2ca649cc24e51e69a3082),(68,p 0xcb29a241cc20e51a48e1882),(564,p 0xcb29a241cc1ce51a38e1882),(68,p 0xcaa9a241cc1ce51a38e1882),(67,p 0xca68a241cc1ce51a38e1882),(113,p 0x174d13c739838e1082),(361,p 0x842038a1082)] ?_
  decide +kernel

theorem step3953 : Forces 13 101 6 [2,0,0,0,0,1,5,0,0,0,4,3] [] Required := by
  refine priced 10003 [(278,p 0xcb2c98838c4189a279e3882),(833,p 0xcb2992838841879a4922082),(278,p 0xca6890838841879238e1882)] ?_
  decide +kernel

end Pure13L101
