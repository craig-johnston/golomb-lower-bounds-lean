import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1232 : Forces 13 101 5 [0,0,0,1,0,0,0,0,0,0,3,2] [4] Required := by
  refine priced 18 [(1,p 0x32cb29a688e520b2cb),(1,p 0x32ca69a278c5209249),(1,p 0x329a689e68a52071c7),(6,p 0x3)] ?_
  decide +kernel

theorem step9604 : Forces 13 101 7 [4,0,0,1,0,0,0,0,0,0,3,2] [6] Required := by
  refine priced 18 [(1,p 0x196594d34472905962882),(1,p 0x196534d13c62904922082),(1,p 0x194d344f34529038e1882)] ?_
  decide +kernel

theorem step21074 : Forces 13 101 8 [4,6,0,1,0,0,0,0,0,0,3,2] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca69a239482c518828c2),(1,p 0xcb29a689e314824418820c2),(1,p 0xca69a279a29481c318818c2)] ?_
  decide +kernel

theorem step21075 : Forces 13 101 8 [4,6,7,1,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x6596534d11ca40a51852882942),(1,p 0xcb29a689e3148),(1,p 0xca69a279a2948)] ?_
  decide +kernel

theorem step21076 : Forces 13 101 8 [4,6,0,1,7,0,0,0,0,0,3,2] [] Required := by
  refine priced 9998 [(89,p 0x6596534c8314418834618830c2),(90,p 0x6596534c8314398834518828c2),(714,p 0x6596534c831439882c518828c2),(89,p 0x65955344831439882c518828c2),(89,p 0x6594d144731439882c518828c2),(179,p 0x294a1e318c)] ?_
  decide +kernel

theorem step48198 : Forces 13 101 9 [4,6,0,1,0,7,0,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step48199 : Forces 13 101 9 [4,6,8,1,0,7,0,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32cb299273111ca40a51852882942),(1,p 0x6594d320e61e3148),(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step48200 : Forces 13 101 9 [4,6,0,1,8,7,0,0,0,0,3,2] [] Required := by
  refine priced 9998 [(769,p 0x32cb2a92730839441c83c618830c2),(385,p 0xba689e39cc)] ?_
  decide +kernel

theorem step48201 : Forces 13 101 9 [4,6,0,1,0,7,8,0,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x32caa4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step98550 : Forces 13 101 10 [4,6,0,1,0,7,0,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step98551 : Forces 13 101 10 [4,6,9,1,0,7,0,8,0,0,3,2] [] Required := by
  refine collision 0 2 2 4 10 ?_
  decide +kernel

theorem step98552 : Forces 13 101 10 [4,6,0,1,9,7,0,8,0,0,3,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step251755 : Forces 13 101 12 [4,6,0,1,0,7,9,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251756 : Forces 13 101 12 [4,6,11,1,0,7,9,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 17 ?_
  decide +kernel

theorem step251757 : Forces 13 101 12 [4,6,0,1,11,7,9,8,0,0,3,2] [] Required := by
  refine priced 9998 [(345,p 0x65931281893894984a4a34618828c2),(689,p 0x1964a4a04a4e2c518820c2),(345,p 0x1925290e18c4)] ?_
  decide +kernel

theorem step251758 : Forces 13 101 12 [4,6,0,1,0,7,9,8,11,0,3,2] [] Required := by
  refine priced 10001 [(471,p 0x64c52462902d4722414834518828c2),(117,p 0x3262922d481e39482c518820c2),(118,p 0x1931491e39482c418820c2),(235,p 0x1931491e314824418820c2),(353,p 0x192d491a314824418820c2)] ?_
  decide +kernel

theorem step251759 : Forces 13 101 12 [4,6,0,1,0,7,9,8,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step164590 : Forces 13 101 11 [4,6,0,1,0,7,9,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step251755 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251756⟩, True.intro⟩, step251757⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251758⟩, step251759⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98553 : Forces 13 101 10 [4,6,0,1,0,7,9,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step164590
  decide +kernel

theorem step98554 : Forces 13 101 10 [4,6,0,1,0,7,0,8,9,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314918a41324e61e394834518820c2),(1,p 0x19314914a41324e61e39482c418820c2)] ?_
  decide +kernel

theorem step251760 : Forces 13 101 12 [4,6,0,1,0,7,0,8,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251761 : Forces 13 101 12 [4,6,11,1,0,7,0,8,0,9,3,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step251762 : Forces 13 101 12 [4,6,0,1,11,7,0,8,0,9,3,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step403290 : Forces 13 101 14 [4,6,0,1,0,7,11,8,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403291 : Forces 13 101 14 [4,6,13,1,0,7,11,8,0,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step403292 : Forces 13 101 14 [4,6,0,1,13,7,11,8,0,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step403293 : Forces 13 101 14 [4,6,0,1,0,7,11,8,13,9,3,2] [] Required := by
  refine priced 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] ?_
  decide +kernel

theorem step348128 : Forces 13 101 13 [4,6,0,1,0,7,11,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step403290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403291⟩, True.intro⟩, step403292⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251763 : Forces 13 101 12 [4,6,0,1,0,7,11,8,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step348128
  decide +kernel

theorem step251764 : Forces 13 101 12 [4,6,0,1,0,7,0,8,11,9,3,2] [] Required := by
  refine priced 10002 [(323,p 0x1524e622414834618828c2),(645,p 0x1324e61e39482c418820c2),(322,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step164591 : Forces 13 101 11 [4,6,0,1,0,7,0,8,0,9,3,2] [] Required := by
  refine splitGap ?_ step251760 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251761⟩, True.intro⟩, step251762⟩, True.intro⟩, step251763⟩, True.intro⟩, step251764⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98555 : Forces 13 101 10 [4,6,0,1,0,7,0,8,0,9,3,2] [] Required := by
  refine advance 0 2 ?_ step164591
  decide +kernel

theorem step48202 : Forces 13 101 9 [4,6,0,1,0,7,0,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step98550 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98551⟩, True.intro⟩, step98552⟩, True.intro⟩, step98553⟩, True.intro⟩, step98554⟩, step98555⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48203 : Forces 13 101 9 [4,6,0,1,0,7,0,0,8,0,3,2] [] Required := by
  refine priced 8 [(1,p 0x3262925d324e61e39482c518820c2)] ?_
  decide +kernel

theorem step48204 : Forces 13 101 9 [4,6,0,1,0,7,0,0,0,8,3,2] [] Required := by
  refine priced 7 [(1,p 0x1955320e61e39482c418820c2)] ?_
  decide +kernel

theorem step21077 : Forces 13 101 8 [4,6,0,1,0,7,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step48198 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48199⟩, True.intro⟩, step48200⟩, True.intro⟩, step48201⟩, step48202⟩, step48203⟩, step48204⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48205 : Forces 13 101 9 [4,6,0,1,0,0,7,0,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x65964941c9a239482c518828c2),(1,p 0x6594c941c89e314824418820c2),(1,p 0x6534c841c79a29481c318818c2)] ?_
  decide +kernel

theorem step48206 : Forces 13 101 9 [4,6,8,1,0,0,7,0,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32cb24a0e4d11ca40a51852882942),(1,p 0x6594c941c89e3148),(1,p 0x6534c841c79a2948)] ?_
  decide +kernel

theorem step48207 : Forces 13 101 9 [4,6,0,1,8,0,7,0,0,0,3,2] [] Required := by
  refine priced 10003 [(220,p 0x32cb2620e4c831441882c518828c2),(110,p 0x32caa520e44831439882c518828c2),(769,p 0x32caa4a0e44831439882c518820c2),(110,p 0x32caa4a0e44731439882c518820c2),(110,p 0x2a4a52)] ?_
  decide +kernel

theorem step48208 : Forces 13 101 9 [4,6,0,1,0,8,7,0,0,0,3,2] [] Required := by
  refine priced 7 [(1,p 0x32caa4a0e21061e39482c418820c2)] ?_
  decide +kernel

theorem step98556 : Forces 13 101 10 [4,6,0,1,0,0,7,8,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step98557 : Forces 13 101 10 [4,6,9,1,0,0,7,8,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step98558 : Forces 13 101 10 [4,6,0,1,9,0,7,8,0,0,3,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step251765 : Forces 13 101 12 [4,6,0,1,0,9,7,8,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251766 : Forces 13 101 12 [4,6,11,1,0,9,7,8,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0xcb2625025271293111ca40a51852882942),(1,p 0xcb24a5025271e3148),(1,p 0x65325281a2948)] ?_
  decide +kernel

theorem step251767 : Forces 13 101 12 [4,6,0,1,11,9,7,8,0,0,3,2] [] Required := by
  refine priced 9998 [(345,p 0x65931281893894984a4a34618828c2),(689,p 0x1964a4a04a4e2c518820c2),(345,p 0x1925290e18c4)] ?_
  decide +kernel

theorem step251768 : Forces 13 101 12 [4,6,0,1,0,9,7,8,11,0,3,2] [] Required := by
  refine priced 10001 [(625,p 0x64c52462902d4722414834518828c2),(313,p 0x325a9229481a314824418820c2),(312,p 0x1929491a314824418820c2)] ?_
  decide +kernel

theorem step251769 : Forces 13 101 12 [4,6,0,1,0,9,7,8,0,11,3,2] [] Required := by
  refine collision 5 7 9 12 16 ?_
  decide +kernel

theorem step164592 : Forces 13 101 11 [4,6,0,1,0,9,7,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step251765 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251766⟩, True.intro⟩, step251767⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251768⟩, step251769⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98559 : Forces 13 101 10 [4,6,0,1,0,9,7,8,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step164592
  decide +kernel

theorem step98560 : Forces 13 101 10 [4,6,0,1,0,0,7,8,9,0,3,2] [] Required := by
  refine priced 10001 [(417,p 0x19314918a40a51c99e39482c518828c2),(208,p 0xc98a48a52099e39482c518828c2),(625,p 0xc98a48a52099e39482c418820c2)] ?_
  decide +kernel

theorem step98561 : Forces 13 101 10 [4,6,0,1,0,0,7,8,0,9,3,2] [] Required := by
  refine priced 9999 [(769,p 0xc98940a49c89e39482c418820c2),(2308,p 0x12948f2c529020c6)] ?_
  decide +kernel

theorem step48209 : Forces 13 101 9 [4,6,0,1,0,0,7,8,0,0,3,2] [] Required := by
  refine splitGap ?_ step98556 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98557⟩, True.intro⟩, step98558⟩, step98559⟩, True.intro⟩, True.intro⟩, step98560⟩, step98561⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48210 : Forces 13 101 9 [4,6,0,1,0,0,7,0,8,0,3,2] [] Required := by
  refine priced 10001 [(417,p 0x32629264a41c99e39482c518820c2),(833,p 0x32629254941c99e39482c518820c2)] ?_
  decide +kernel

theorem step48211 : Forces 13 101 9 [4,6,0,1,0,0,7,0,0,8,3,2] [] Required := by
  refine priced 9999 [(370,p 0x1964a41c89e39482c418820c2),(741,p 0x1954941c89e39482c418820c2),(1111,p 0x26890838f2c529020c6)] ?_
  decide +kernel

theorem step21078 : Forces 13 101 8 [4,6,0,1,0,0,7,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step48205 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48206⟩, True.intro⟩, step48207⟩, step48208⟩, True.intro⟩, step48209⟩, step48210⟩, step48211⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48212 : Forces 13 101 9 [4,6,0,1,0,0,0,7,0,0,3,2] [8] Required := by
  refine priced 18 [(1,p 0x6593128269a239482c518828c2),(1,p 0x65925282689e314824418820c2),(1,p 0x65325282279a29481c318818c2)] ?_
  decide +kernel

theorem step48213 : Forces 13 101 9 [4,6,8,1,0,0,0,7,0,0,3,2] [] Required := by
  refine priced 18 [(1,p 0x32c9894134d11ca40a51852882942),(1,p 0x65925282689e3148),(1,p 0x65325282279a2948)] ?_
  decide +kernel

theorem step48214 : Forces 13 101 9 [4,6,0,1,8,0,0,7,0,0,3,2] [] Required := by
  refine priced 10001 [(857,p 0x32c9894134c831439882c518828c2),(286,p 0x32c92941144831439882c518820c2)] ?_
  decide +kernel

theorem step98562 : Forces 13 101 10 [4,6,0,1,0,8,0,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step98563 : Forces 13 101 10 [4,6,9,1,0,8,0,7,0,0,3,2] [] Required := by
  refine collision 0 2 2 4 10 ?_
  decide +kernel

theorem step98564 : Forces 13 101 10 [4,6,0,1,9,8,0,7,0,0,3,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step251770 : Forces 13 101 12 [4,6,0,1,0,8,9,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251771 : Forces 13 101 12 [4,6,11,1,0,8,9,7,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step251772 : Forces 13 101 12 [4,6,0,1,11,8,9,7,0,0,3,2] [] Required := by
  refine priced 9998 [(345,p 0x65931281893894984a4a34618828c2),(689,p 0x1964a4a04a4e2c518820c2),(345,p 0x1925290e18c4)] ?_
  decide +kernel

theorem step251773 : Forces 13 101 12 [4,6,0,1,0,8,9,7,11,0,3,2] [] Required := by
  refine priced 10001 [(625,p 0x64c52462902d4722414834518828c2),(313,p 0x325a9229481a314824418820c2),(312,p 0x1929491a314824418820c2)] ?_
  decide +kernel

theorem step251774 : Forces 13 101 12 [4,6,0,1,0,8,9,7,0,11,3,2] [] Required := by
  refine collision 6 8 9 12 16 ?_
  decide +kernel

theorem step164593 : Forces 13 101 11 [4,6,0,1,0,8,9,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step251770 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251771⟩, True.intro⟩, step251772⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251773⟩, step251774⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98565 : Forces 13 101 10 [4,6,0,1,0,8,9,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step164593
  decide +kernel

theorem step98566 : Forces 13 101 10 [4,6,0,1,0,8,0,7,9,0,3,2] [] Required := by
  refine priced 16 [(1,p 0x19314918a41324e61e394834518820c2),(1,p 0x19314914a41324e61e39482c418820c2)] ?_
  decide +kernel

theorem step251775 : Forces 13 101 12 [4,6,0,1,0,8,0,7,0,9,3,2] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step251776 : Forces 13 101 12 [4,6,11,1,0,8,0,7,0,9,3,2] [] Required := by
  refine collision 2 4 9 11 12 ?_
  decide +kernel

theorem step251777 : Forces 13 101 12 [4,6,0,1,11,8,0,7,0,9,3,2] [] Required := by
  refine collision 3 5 9 11 12 ?_
  decide +kernel

theorem step403294 : Forces 13 101 14 [4,6,0,1,0,8,11,7,0,9,3,2] [13] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step403295 : Forces 13 101 14 [4,6,13,1,0,8,11,7,0,9,3,2] [] Required := by
  refine collision 2 4 9 12 14 ?_
  decide +kernel

theorem step403296 : Forces 13 101 14 [4,6,0,1,13,8,11,7,0,9,3,2] [] Required := by
  refine collision 3 5 9 12 14 ?_
  decide +kernel

theorem step403297 : Forces 13 101 14 [4,6,0,1,0,8,11,7,13,9,3,2] [] Required := by
  refine priced 6 [(1,p 0x22314824418820c2)] ?_
  decide +kernel

theorem step348129 : Forces 13 101 13 [4,6,0,1,0,8,11,7,0,9,3,2] [] Required := by
  refine splitGap ?_ step403294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step403295⟩, True.intro⟩, step403296⟩, True.intro⟩, True.intro⟩, True.intro⟩, step403297⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step251778 : Forces 13 101 12 [4,6,0,1,0,8,11,7,0,9,3,2] [] Required := by
  refine advance 9 11 ?_ step348129
  decide +kernel

theorem step251779 : Forces 13 101 12 [4,6,0,1,0,8,0,7,11,9,3,2] [] Required := by
  refine priced 10002 [(323,p 0x1524e622414834618828c2),(645,p 0x1324e61e39482c418820c2),(322,p 0x1120e61a314824418820c2)] ?_
  decide +kernel

theorem step164594 : Forces 13 101 11 [4,6,0,1,0,8,0,7,0,9,3,2] [] Required := by
  refine splitGap ?_ step251775 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251776⟩, True.intro⟩, step251777⟩, True.intro⟩, step251778⟩, True.intro⟩, step251779⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98567 : Forces 13 101 10 [4,6,0,1,0,8,0,7,0,9,3,2] [] Required := by
  refine advance 0 2 ?_ step164594
  decide +kernel

theorem step48215 : Forces 13 101 9 [4,6,0,1,0,8,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step98562 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98563⟩, True.intro⟩, step98564⟩, True.intro⟩, step98565⟩, True.intro⟩, step98566⟩, step98567⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98568 : Forces 13 101 10 [4,6,0,1,0,0,8,7,0,0,3,2] [9] Required := by
  refine priced 18 [(1,p 0x32c98940949c9a239482c518828c2),(1,p 0x32c92940949c89e314824418820c2),(1,p 0x194c94a079a29481c318818c2)] ?_
  decide +kernel

theorem step98569 : Forces 13 101 10 [4,6,9,1,0,0,8,7,0,0,3,2] [] Required := by
  refine collision 1 3 6 8 15 ?_
  decide +kernel

theorem step98570 : Forces 13 101 10 [4,6,0,1,9,0,8,7,0,0,3,2] [] Required := by
  refine collision 0 2 3 5 10 ?_
  decide +kernel

theorem step251780 : Forces 13 101 12 [4,6,0,1,0,9,8,7,0,0,3,2] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step251781 : Forces 13 101 12 [4,6,11,1,0,9,8,7,0,0,3,2] [] Required := by
  refine collision 1 3 5 7 17 ?_
  decide +kernel

theorem step251782 : Forces 13 101 12 [4,6,0,1,11,9,8,7,0,0,3,2] [] Required := by
  refine priced 9998 [(345,p 0x65931281893894984a4a34618828c2),(689,p 0x1964a4a04a4e2c518820c2),(345,p 0x1925290e18c4)] ?_
  decide +kernel

theorem step251783 : Forces 13 101 12 [4,6,0,1,0,9,8,7,11,0,3,2] [] Required := by
  refine priced 10001 [(625,p 0x64c52462902d4722414834518828c2),(313,p 0x325a9229481a314824418820c2),(312,p 0x1929491a314824418820c2)] ?_
  decide +kernel

theorem step348130 : Forces 13 101 13 [4,6,0,1,0,9,8,7,0,11,3,2] [12] Required := by
  refine priced 18 [(1,p 0x64c4a04a4e25262239482c518828c2),(1,p 0x324a5025271e314824418820c2),(1,p 0x1325281a29481c318818c2)] ?_
  decide +kernel

theorem step348131 : Forces 13 101 13 [4,6,12,1,0,9,8,7,0,11,3,2] [] Required := by
  refine priced 9999 [(1304,p 0x32525025271e3148),(435,p 0x2929162948),(2609,p 0x294a)] ?_
  decide +kernel

theorem step348132 : Forces 13 101 13 [4,6,0,1,12,9,8,7,0,11,3,2] [] Required := by
  refine priced 10004 [(698,p 0xc98940c49c4a4c34618828c2),(465,p 0x264a5024418818c2)] ?_
  decide +kernel

theorem step348133 : Forces 13 101 13 [4,6,0,1,0,9,8,7,12,11,3,2] [] Required := by
  refine priced 10001 [(714,p 0x2241482c518828c2),(715,p 0x1a294824418818c2)] ?_
  decide +kernel

theorem step251784 : Forces 13 101 12 [4,6,0,1,0,9,8,7,0,11,3,2] [] Required := by
  refine splitGap ?_ step348130 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step348131⟩, True.intro⟩, step348132⟩, True.intro⟩, True.intro⟩, True.intro⟩, step348133⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step164595 : Forces 13 101 11 [4,6,0,1,0,9,8,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step251780 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step251781⟩, True.intro⟩, step251782⟩, True.intro⟩, True.intro⟩, True.intro⟩, step251783⟩, step251784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step98571 : Forces 13 101 10 [4,6,0,1,0,9,8,7,0,0,3,2] [] Required := by
  refine advance 0 2 ?_ step164595
  decide +kernel

theorem step98572 : Forces 13 101 10 [4,6,0,1,0,0,8,7,9,0,3,2] [] Required := by
  refine priced 10001 [(417,p 0x19314918a40a51c99e39482c518828c2),(208,p 0xc98a48a52099e39482c518828c2),(625,p 0xc98a48a52099e39482c418820c2)] ?_
  decide +kernel

theorem step98573 : Forces 13 101 10 [4,6,0,1,0,0,8,7,0,9,3,2] [] Required := by
  refine priced 9999 [(769,p 0xc98940a49c89e39482c418820c2),(2308,p 0x12948f2c529020c6)] ?_
  decide +kernel

theorem step48216 : Forces 13 101 9 [4,6,0,1,0,0,8,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step98568 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step98569⟩, True.intro⟩, step98570⟩, step98571⟩, True.intro⟩, True.intro⟩, step98572⟩, step98573⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48217 : Forces 13 101 9 [4,6,0,1,0,0,0,7,8,0,3,2] [] Required := by
  refine priced 10002 [(27,p 0x32629231482a9a2394834618830c2),(826,p 0x3262923148269a239482c518828c2),(320,p 0x32629229482699a314824418820c2),(54,p 0x294a22796294824418820c2),(213,p 0x1e318c)] ?_
  decide +kernel

theorem step48218 : Forces 13 101 9 [4,6,0,1,0,0,0,7,0,8,3,2] [] Required := by
  refine priced 10000 [(189,p 0x193128268a2414834518828c2),(754,p 0x1931282689e39482c518820c2),(189,p 0x1929282289a31482c418820c2),(377,p 0x4a5244d2c529020c6),(1510,p 0x1e318c)] ?_
  decide +kernel

theorem step21079 : Forces 13 101 8 [4,6,0,1,0,0,0,7,0,0,3,2] [] Required := by
  refine splitGap ?_ step48212 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48213⟩, True.intro⟩, step48214⟩, step48215⟩, step48216⟩, True.intro⟩, step48217⟩, step48218⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21080 : Forces 13 101 8 [4,6,0,1,0,0,0,0,7,0,3,2] [] Required := by
  refine priced 8 [(1,p 0x64c524ba699e39482c518820c2)] ?_
  decide +kernel

theorem step21081 : Forces 13 101 8 [4,6,0,1,0,0,0,0,0,7,3,2] [] Required := by
  refine collision 0 2 9 11 10 ?_
  decide +kernel

theorem step9605 : Forces 13 101 7 [4,6,0,1,0,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step21074 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21075⟩, True.intro⟩, step21076⟩, step21077⟩, step21078⟩, step21079⟩, step21080⟩, step21081⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9606 : Forces 13 101 7 [4,0,6,1,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 10004 [(198,p 0xcb2cb2ba2414820a31a3082),(39,p 0xcb2cae99e39481ca3162882),(237,p 0xcb2baa89e314818a3162882),(40,p 0xcb2ba689e314818a3122082),(277,p 0xcb29a689e314814a3122082),(39,p 0xcb29a689a314814a3122082),(296,p 0xcaa9a289a294814a3122082),(317,p 0x6554d144d14a4122082)] ?_
  decide +kernel

theorem step9607 : Forces 13 101 7 [4,0,0,1,6,0,0,0,0,0,3,2] [] Required := by
  refine priced 10002 [(471,p 0xcb2cae99062883106962882),(117,p 0xcb2ba688e62873105962082),(118,p 0xcb29a688e62873105922082),(118,p 0xcb29a688e62863104922082),(117,p 0xcb29a288e62863104922082),(353,p 0xcae9a288c62863104922082),(1177,p 0x1084)] ?_
  decide +kernel

theorem step9608 : Forces 13 101 7 [4,0,0,1,0,6,0,0,0,0,3,2] [] Required := by
  refine priced 10003 [(1429,p 0xcb2aa641cc3c72905922082),(1428,p 0x84201084)] ?_
  decide +kernel

theorem step9609 : Forces 13 101 7 [4,0,0,1,0,0,6,0,0,0,3,2] [] Required := by
  refine priced 9997 [(333,p 0xcb2c9883934482906962882),(667,p 0xcb2a9283913c72905922082),(333,p 0xcaa99083913462904922082)] ?_
  decide +kernel

theorem step9610 : Forces 13 101 7 [4,0,0,1,0,0,0,6,0,0,3,2] [] Required := by
  refine priced 3334 [(95,p 0xcb262506534482906962882),(116,p 0xcb262505534482906962882),(42,p 0xcb262504d13462905922082),(148,p 0xcaa4a504513462904922082),(21,p 0x62943c631848a1082),(42,p 0x63181084)] ?_
  decide +kernel

theorem step9611 : Forces 13 101 7 [4,0,0,1,0,0,0,0,6,0,3,2] [] Required := by
  refine priced 10000 [(667,p 0xc98a4994d34472905962882),(666,p 0xc98a4934d13c62904922082)] ?_
  decide +kernel

theorem step9612 : Forces 13 101 7 [4,0,0,1,0,0,0,0,0,6,3,2] [] Required := by
  refine priced 40 [(1,p 0x6594d13c72906922082),(2,p 0x6594d13c72905922082),(1,p 0x6554513c62905922082),(1,p 0x5d144f34529048a1082),(2,p 0x55144f2c529048a1082),(5,p 0x44f34529438a1082)] ?_
  decide +kernel

theorem step3745 : Forces 13 101 6 [4,0,0,1,0,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step9604 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step9605⟩, step9606⟩, True.intro⟩, step9607⟩, step9608⟩, step9609⟩, step9610⟩, step9611⟩, step9612⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step1233 : Forces 13 101 5 [4,0,0,1,0,0,0,0,0,0,3,2] [] Required := by
  refine advance 10 12 ?_ step3745
  decide +kernel

theorem step1234 : Forces 13 101 5 [0,4,0,1,0,0,0,0,0,0,3,2] [] Required := by
  refine priced 8 [(1,p 0x196574d13c729058a3109),(1,p 0x2278c6305)] ?_
  decide +kernel

theorem step1235 : Forces 13 101 5 [0,0,4,1,0,0,0,0,0,0,3,2] [] Required := by
  refine collision 2 4 10 12 5 ?_
  decide +kernel

theorem step1236 : Forces 13 101 5 [0,0,0,1,4,0,0,0,0,0,3,2] [] Required := by
  refine collision 3 5 10 12 5 ?_
  decide +kernel

theorem step1237 : Forces 13 101 5 [0,0,0,1,0,4,0,0,0,0,3,2] [] Required := by
  refine priced 9999 [(161,p 0x1965954a398890520d34d),(323,p 0x1965954a398890520d349),(161,p 0x196554c839878e5209249),(161,p 0x196534c839878c5209249),(162,p 0x1965344839878c5209249),(161,p 0x1965344839868c5209249),(161,p 0x1955344839868c5209249),(807,p 0x143)] ?_
  decide +kernel

theorem step1238 : Forces 13 101 5 [0,0,0,1,0,0,4,0,0,0,3,2] [] Required := by
  refine priced 9998 [(333,p 0x19659310726890520d2cb),(667,p 0x1965525072278e520b249),(333,p 0x1955321072268c5209249),(1334,p 0x143)] ?_
  decide +kernel

theorem step1239 : Forces 13 101 5 [0,0,0,1,0,0,0,4,0,0,3,2] [] Required := by
  refine priced 10001 [(623,p 0x1964c4a0ba6890520d2cb),(32,p 0x1964c4a09a268c520d2c9),(64,p 0x1964c4a09a268c5209249),(32,p 0x1964b4a08a268c5209249),(479,p 0x195494a08a268c5209249),(16,p 0x314a0c6309145),(64,p 0xa528318c145)] ?_
  decide +kernel

theorem step1240 : Forces 13 101 5 [0,0,0,1,0,0,0,0,4,0,3,2] [] Required := by
  refine priced 10002 [(471,p 0x19314932ba6890520d2cb),(117,p 0x1931492e9a278e520b2c9),(118,p 0x193149269a278e520b249),(118,p 0x193149269a278c5209249),(117,p 0x193149268a278c5209249),(353,p 0x192d49268a268c5209249),(1177,p 0x143),(2353,p 0x3)] ?_
  decide +kernel

theorem step1241 : Forces 13 101 5 [0,0,0,1,0,0,0,0,0,4,3,2] [] Required := by
  refine priced 10003 [(51,p 0xcb2ba6890520d34b),(434,p 0xcb2aa2890520b2cb),(51,p 0xcb29a278e520b249),(127,p 0xcaa9a278e520b249),(51,p 0xcaa9a278c5209249),(230,p 0xca69a278c5209249),(178,p 0xca68a278c5209249),(51,p 0xca68a268c5209249),(205,p 0xba68a268c5209249),(204,p 0x89e318c145),(306,p 0x143)] ?_
  decide +kernel

theorem step301 : Forces 13 101 4 [0,0,0,1,0,0,0,0,0,0,3,2] [] Required := by
  refine splitGap ?_ step1232 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, step1233⟩, step1234⟩, step1235⟩, True.intro⟩, step1236⟩, step1237⟩, step1238⟩, step1239⟩, step1240⟩, step1241⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step56 : Forces 13 101 3 [0,0,0,0,1,0,0,0,0,0,0,0] [2] Required := by
  refine priced 18 [(1,p 0x32cb2cb29a6418a3cb2cb),(1,p 0x32cb2ca69a2398a349249),(1,p 0x32cb29a689e318a2c71c7),(6,p 0x18c603)] ?_
  decide +kernel

theorem step302 : Forces 13 101 4 [2,0,0,0,1,0,0,0,0,0,0,0] [3] Required := by
  refine priced 18 [(1,p 0x196596594d320c51e5962882),(1,p 0x196596534d11cc51a4922082),(1,p 0x196594d344f18c51638e1882),(6,p 0x6318)] ?_
  decide +kernel

end Pure13L101
