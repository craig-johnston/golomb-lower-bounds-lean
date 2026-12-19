import Pure14L118C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure14L118
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step22294 : Forces 14 118 10 [3,1,0,0,0,0,7,0,5,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd524b94839344f34518828c2),(2,p 0x1b6ca524a9283913cd24418820c2),(2,p 0x6ca528990838f3491c318818c2)] ?_
  decide +kernel

theorem step22295 : Forces 14 118 10 [3,1,9,0,0,0,7,0,5,0,0,6,2] [] Required := by
  refine priced 10001 [(299,p 0xdb66a9254a41c9a278a41852082902),(298,p 0xdb66a9254a41c99e68a41852082902),(746,p 0xdae52924c941c79e58841842082102),(150,p 0xbaa52924c841c7962108),(447,p 0xb94a5084207962108),(1045,p 0x2e529421081a294a)] ?_
  decide +kernel

theorem step41778 : Forces 14 118 11 [3,1,0,9,0,0,7,0,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c9a2394834518828c2),(2,p 0xdb6529254941c89e314824418820c2),(2,p 0xd94a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step41779 : Forces 14 118 11 [3,1,10,9,0,0,7,0,5,0,0,6,2] [] Required := by
  refine priced 10001 [(714,p 0x6db35492a520e4d11ca40a51852882942),(715,p 0xdb252924c941c89e2948)] ?_
  decide +kernel

theorem step41780 : Forces 14 118 11 [3,1,0,9,10,0,7,0,5,0,0,6,2] [] Required := by
  refine priced 10003 [(526,p 0x6db35492e520e4c8314398834518828c2),(527,p 0x6db31492a4a0e4c831439882c518828c2)] ?_
  decide +kernel

theorem step79934 : Forces 14 118 12 [3,1,0,9,0,10,7,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step79935 : Forces 14 118 12 [3,1,11,9,0,10,7,0,5,0,0,6,2] [] Required := by
  refine priced 10001 [(81,p 0x36d9aa49729071483131ca40c51862883142),(806,p 0x36d9aa495290712830f1ca40a51852882942),(323,p 0x6d52949264a0e21061a2948),(322,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step79936 : Forces 14 118 12 [3,1,0,9,11,10,7,0,5,0,0,6,2] [] Required := by
  refine priced 10000 [(180,p 0x1b6cd524a9483894184a0a34618830c2),(631,p 0x1b6cd524a9483894184a0a2c518828c2),(180,p 0x1b6cd524a928389418420a2c518828c2),(90,p 0xdae52924c941c420c24418820c2)] ?_
  decide +kernel

theorem step79937 : Forces 14 118 12 [3,1,0,9,0,10,7,11,5,0,0,6,2] [] Required := by
  refine priced 33 [(1,p 0x1b6cd5245a9029472239482c518828c2),(2,p 0x1b6cd524529029472239482c518828c2),(1,p 0x6d529491a294824418820c2)] ?_
  decide +kernel

theorem step79938 : Forces 14 118 12 [3,1,0,9,0,10,7,0,5,11,0,6,2] [] Required := by
  refine priced 9998 [(694,p 0x366ad435692e520e250622394834518828c2),(278,p 0x366ad435692a520e25061e31482c518820c2),(139,p 0x1b2d6a2a4a0e21061a294824418820c2)] ?_
  decide +kernel

theorem step79939 : Forces 14 118 12 [3,1,0,9,0,10,7,0,5,0,11,6,2] [] Required := by
  refine collision 5 7 10 12 17 ?_
  decide +kernel

theorem step41781 : Forces 14 118 11 [3,1,0,9,0,10,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step79934 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79935⟩, True.intro⟩, step79936⟩, True.intro⟩, True.intro⟩, step79937⟩, True.intro⟩, step79938⟩, step79939⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41782 : Forces 14 118 11 [3,1,0,9,0,0,7,10,5,0,0,6,2] [] Required := by
  refine priced 10001 [(811,p 0x6db354916a40a51c9a239482c518828c2),(540,p 0x1b54a52479a294824418818c2),(271,p 0xb5ac318c)] ?_
  decide +kernel

theorem step41783 : Forces 14 118 11 [3,1,0,9,0,0,7,0,5,10,0,6,2] [] Required := by
  refine priced 4999 [(345,p 0x6cd5a86ad25ca41c9a2394834518828c2),(172,p 0x6cd5a86ad254a41c99e31482c518820c2)] ?_
  decide +kernel

theorem step79940 : Forces 14 118 12 [3,1,0,9,0,0,7,0,5,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step79941 : Forces 14 118 12 [3,1,11,9,0,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 10001 [(714,p 0x1b35492a520e4d11ca40a51852882942),(715,p 0x3252924c941c89e2948)] ?_
  decide +kernel

theorem step79942 : Forces 14 118 12 [3,1,0,9,11,0,7,0,5,0,10,6,2] [] Required := by
  refine priced 10000 [(667,p 0x1b35492a520e4c831439882c518828c2),(333,p 0x1b35492a4a0e4c831439882c518828c2),(333,p 0x52944c841c398c1c318818c2),(334,p 0x8420318c)] ?_
  decide +kernel

theorem step79943 : Forces 14 118 12 [3,1,0,9,0,11,7,0,5,0,10,6,2] [] Required := by
  refine collision 5 7 10 13 18 ?_
  decide +kernel

theorem step79944 : Forces 14 118 12 [3,1,0,9,0,0,7,11,5,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step79945 : Forces 14 118 12 [3,1,0,9,0,0,7,0,5,11,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step41784 : Forces 14 118 11 [3,1,0,9,0,0,7,0,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step79940 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79941⟩, True.intro⟩, step79942⟩, step79943⟩, True.intro⟩, step79944⟩, True.intro⟩, step79945⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22296 : Forces 14 118 10 [3,1,0,9,0,0,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step41778 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41779⟩, True.intro⟩, step41780⟩, step41781⟩, True.intro⟩, step41782⟩, True.intro⟩, step41783⟩, step41784⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22297 : Forces 14 118 10 [3,1,0,0,9,0,7,0,5,0,0,6,2] [] Required := by
  refine priced 9999 [(833,p 0xdb66a9254a41c990628f2c518828c2),(834,p 0xdaa52924c841c78c628b1c318818c2)] ?_
  decide +kernel

theorem step41785 : Forces 14 118 11 [3,1,0,0,0,9,7,0,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a925ca41c4a0c44f34518828c2),(2,p 0xdb6529254941c420c3cd24418820c2),(2,p 0x1b294a26420e3491c318818c2)] ?_
  decide +kernel

theorem step41786 : Forces 14 118 11 [3,1,10,0,0,9,7,0,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2e52942108162108)] ?_
  decide +kernel

theorem step79946 : Forces 14 118 12 [3,1,0,10,0,9,7,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250622394834518828c2),(2,p 0x6db29492a4a0e21061e314824418820c2),(2,p 0x3652944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step79947 : Forces 14 118 12 [3,1,11,10,0,9,7,0,5,0,0,6,2] [] Required := by
  refine priced 10001 [(81,p 0x36d9aa49729071483131ca40c51862883142),(806,p 0x36d9aa495290712830f1ca40a51852882942),(323,p 0x6d52949264a0e21061a2948),(322,p 0x3652944c841c314a)] ?_
  decide +kernel

theorem step79948 : Forces 14 118 12 [3,1,0,10,11,9,7,0,5,0,0,6,2] [] Required := by
  refine priced 10000 [(180,p 0x1b6cd524a9483894184a0a34618830c2),(631,p 0x1b6cd524a9483894184a0a2c518828c2),(180,p 0x1b6cd524a928389418420a2c518828c2),(90,p 0xdae52924c941c420c24418820c2)] ?_
  decide +kernel

theorem step79949 : Forces 14 118 12 [3,1,0,10,0,9,7,11,5,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step79950 : Forces 14 118 12 [3,1,0,10,0,9,7,0,5,11,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step127998 : Forces 14 118 13 [3,1,0,10,0,9,7,0,5,0,11,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step127999 : Forces 14 118 13 [3,1,12,10,0,9,7,0,5,0,11,6,2] [] Required := by
  refine collision 0 3 5 7 16 ?_
  decide +kernel

theorem step128000 : Forces 14 118 13 [3,1,0,10,12,9,7,0,5,0,11,6,2] [] Required := by
  refine priced 11 [(1,p 0x6cd524b9483894184a0a34618828c2)] ?_
  decide +kernel

theorem step128001 : Forces 14 118 13 [3,1,0,10,0,9,7,12,5,0,11,6,2] [] Required := by
  refine collision 6 8 10 13 19 ?_
  decide +kernel

theorem step128002 : Forces 14 118 13 [3,1,0,10,0,9,7,0,5,12,11,6,2] [] Required := by
  refine collision 8 10 10 12 17 ?_
  decide +kernel

theorem step79951 : Forces 14 118 12 [3,1,0,10,0,9,7,0,5,0,11,6,2] [] Required := by
  refine splitGap ?_ step127998 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step127999⟩, True.intro⟩, step128000⟩, True.intro⟩, True.intro⟩, step128001⟩, True.intro⟩, step128002⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41787 : Forces 14 118 11 [3,1,0,10,0,9,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step79946 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79947⟩, True.intro⟩, step79948⟩, True.intro⟩, True.intro⟩, step79949⟩, True.intro⟩, step79950⟩, step79951⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79952 : Forces 14 118 12 [3,1,0,0,10,9,7,0,5,0,0,6,2] [11] Required := by
  refine priced 58 [(4,p 0x6db35492e520e250610828f34518828c2),(2,p 0x36d94a495250710830d24418820c2),(2,p 0x6ca52899083891c318818c2)] ?_
  decide +kernel

theorem step79953 : Forces 14 118 12 [3,1,11,0,10,9,7,0,5,0,0,6,2] [] Required := by
  refine priced 9999 [(357,p 0x36d9aa497290714830941478c41862083102),(357,p 0x36d9aa495290712830941478c41862082902),(1072,p 0x36a94a4894202108)] ?_
  decide +kernel

theorem step79954 : Forces 14 118 12 [3,1,0,11,10,9,7,0,5,0,0,6,2] [] Required := by
  refine priced 10000 [(180,p 0x1b6cd524a9483894184a0a34618830c2),(631,p 0x1b6cd524a9483894184a0a2c518828c2),(180,p 0x1b6cd524a928389418420a2c518828c2),(90,p 0xdae52924c941c420c24418820c2)] ?_
  decide +kernel

theorem step79955 : Forces 14 118 12 [3,1,0,0,10,9,7,11,5,0,0,6,2] [] Required := by
  refine collision 5 7 7 9 16 ?_
  decide +kernel

theorem step79956 : Forces 14 118 12 [3,1,0,0,10,9,7,0,5,11,0,6,2] [] Required := by
  refine collision 5 7 8 10 16 ?_
  decide +kernel

theorem step79957 : Forces 14 118 12 [3,1,0,0,10,9,7,0,5,0,11,6,2] [] Required := by
  refine collision 4 6 10 13 19 ?_
  decide +kernel

theorem step41788 : Forces 14 118 11 [3,1,0,0,10,9,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step79952 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79953⟩, step79954⟩, True.intro⟩, True.intro⟩, True.intro⟩, step79955⟩, True.intro⟩, step79956⟩, step79957⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41789 : Forces 14 118 11 [3,1,0,0,0,9,7,10,5,0,0,6,2] [] Required := by
  refine priced 9999 [(196,p 0x6db35491aa40b51c528c4d334618830c2),(196,p 0x36d98a48a520528e44d24418820c2),(490,p 0x1b6ca52452903cd24418820c2),(294,p 0x1b5ca52452903cd24418820c2),(589,p 0xdaa529234b1c318818c2)] ?_
  decide +kernel

theorem step41790 : Forces 14 118 11 [3,1,0,0,0,9,7,0,5,10,0,6,2] [] Required := by
  refine priced 10001 [(189,p 0x6cd5a86ad254a41c520c44f34618828c2),(566,p 0x6cd5a86ad254a41c4a0c44f2c518820c2),(377,p 0x6cd5a85ad254941c4a0c3cd24418820c2),(189,p 0xc5ac42103491c318818c2),(188,p 0xb5ac42103491c318818c2)] ?_
  decide +kernel

theorem step41791 : Forces 14 118 11 [3,1,0,0,0,9,7,0,5,0,10,6,2] [] Required := by
  refine collision 5 7 10 12 16 ?_
  decide +kernel

theorem step22298 : Forces 14 118 10 [3,1,0,0,0,9,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step41785 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41786⟩, step41787⟩, step41788⟩, True.intro⟩, True.intro⟩, step41789⟩, True.intro⟩, step41790⟩, step41791⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22299 : Forces 14 118 10 [3,1,0,0,0,0,7,9,5,0,0,6,2] [] Required := by
  refine priced 10001 [(175,p 0xdb66a92354818a3954d134518828c2),(176,p 0xdb66a922d4814a3934cf2c518828c2),(351,p 0xdb66a92294814a39344f2c518828c2),(526,p 0x36a94a49134b24318818c2),(351,p 0x36a94a48f2cb24318818c2)] ?_
  decide +kernel

theorem step22300 : Forces 14 118 10 [3,1,0,0,0,0,7,0,5,9,0,6,2] [] Required := by
  refine priced 10002 [(175,p 0xd9ab50d5a4b94839544f2c518828c2),(702,p 0xd9ab50d5a4a94839344f2c518828c2),(176,p 0xd9ab50b5a4a9283913cb24418820c2),(175,p 0xd5ac990838f3491c318818c2),(176,p 0x2d6b10840f2c91c318818c2)] ?_
  decide +kernel

theorem step41792 : Forces 14 118 11 [3,1,0,0,0,0,7,0,5,0,9,6,2] [10] Required := by
  refine priced 58 [(4,p 0x6cd524b94839344f34518828c2),(2,p 0x6ca524a9283913cd24418820c2),(2,p 0xa528990838f3491c318818c2)] ?_
  decide +kernel

theorem step41793 : Forces 14 118 11 [3,1,10,0,0,0,7,0,5,0,9,6,2] [] Required := by
  refine priced 10 [(1,p 0x366a9254941c99e68a41852082902),(1,p 0x52944c841c79a2108)] ?_
  decide +kernel

theorem step79958 : Forces 14 118 12 [3,1,0,10,0,0,7,0,5,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c9a2394834518828c2),(2,p 0x36529254941c89e314824418820c2),(2,p 0x14a51321071e314a1c318818c2)] ?_
  decide +kernel

theorem step79959 : Forces 14 118 12 [3,1,11,10,0,0,7,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step79960 : Forces 14 118 12 [3,1,0,10,11,0,7,0,5,0,9,6,2] [] Required := by
  refine priced 10000 [(667,p 0x1b35492a520e4c831439882c518828c2),(333,p 0x1b35492a4a0e4c831439882c518828c2),(333,p 0x52944c841c398c1c318818c2),(334,p 0x8420318c)] ?_
  decide +kernel

theorem step128003 : Forces 14 118 13 [3,1,0,10,0,11,7,0,5,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250622394834518828c2),(2,p 0x1b29492a4a0e21061e314824418820c2),(2,p 0x52944c841c314a1c318818c2)] ?_
  decide +kernel

theorem step128004 : Forces 14 118 13 [3,1,12,10,0,11,7,0,5,0,9,6,2] [] Required := by
  refine priced 10000 [(769,p 0x366a9254941c4a0c3c72902946),(1539,p 0x2a52924c841c314a),(1538,p 0x294a)] ?_
  decide +kernel

theorem step158290 : Forces 14 118 14 [3,1,0,10,12,11,7,0,5,0,9,6,2] [13] Required := by
  refine priced 58 [(4,p 0x6cd524b948389418420a34518828c2),(2,p 0x36529254941c420c24418820c2),(2,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step158291 : Forces 14 118 14 [3,1,13,10,12,11,7,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 13 17 ?_
  decide +kernel

theorem step158292 : Forces 14 118 14 [3,1,0,10,12,11,7,13,5,0,9,6,2] [] Required := by
  refine collision 5 7 7 9 18 ?_
  decide +kernel

theorem step158293 : Forces 14 118 14 [3,1,0,10,12,11,7,0,5,13,9,6,2] [] Required := by
  refine collision 4 7 9 13 30 ?_
  decide +kernel

theorem step128005 : Forces 14 118 13 [3,1,0,10,12,11,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step158290 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158291⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step158292⟩, True.intro⟩, step158293⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step128006 : Forces 14 118 13 [3,1,0,10,0,11,7,12,5,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step128007 : Forces 14 118 13 [3,1,0,10,0,11,7,0,5,12,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step79961 : Forces 14 118 12 [3,1,0,10,0,11,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step128003 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128004⟩, True.intro⟩, step128005⟩, True.intro⟩, True.intro⟩, step128006⟩, True.intro⟩, step128007⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79962 : Forces 14 118 12 [3,1,0,10,0,0,7,11,5,0,9,6,2] [] Required := by
  refine priced 10001 [(811,p 0x1b354916a40a51c9a239482c518828c2),(540,p 0x54a52479a294824418818c2)] ?_
  decide +kernel

theorem step79963 : Forces 14 118 12 [3,1,0,10,0,0,7,0,5,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c9a2394834518828c2),(2,p 0x54941c89e314824418820c2),(2,p 0x1321071e314a1c318818c2)] ?_
  decide +kernel

theorem step41794 : Forces 14 118 11 [3,1,0,10,0,0,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step79958 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79959⟩, True.intro⟩, step79960⟩, step79961⟩, True.intro⟩, step79962⟩, True.intro⟩, step79963⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79964 : Forces 14 118 12 [3,1,0,0,10,0,7,0,5,0,9,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a925ca41c990628f34518828c2),(2,p 0x36529254941c88e628d24418820c2),(2,p 0x52944c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step79965 : Forces 14 118 12 [3,1,11,0,10,0,7,0,5,0,9,6,2] [] Required := by
  refine collision 0 3 10 12 15 ?_
  decide +kernel

theorem step79966 : Forces 14 118 12 [3,1,0,11,10,0,7,0,5,0,9,6,2] [] Required := by
  refine priced 10000 [(667,p 0x1b35492a520e4c831439882c518828c2),(333,p 0x1b35492a4a0e4c831439882c518828c2),(333,p 0x52944c841c398c1c318818c2),(334,p 0x8420318c)] ?_
  decide +kernel

theorem step128008 : Forces 14 118 13 [3,1,0,0,10,11,7,0,5,0,9,6,2] [12] Required := by
  refine priced 58 [(4,p 0x1b35492e520e250610828f34518828c2),(2,p 0xd94a495250710830d24418820c2),(2,p 0xa52899083891c318818c2)] ?_
  decide +kernel

theorem step128009 : Forces 14 118 13 [3,1,12,0,10,11,7,0,5,0,9,6,2] [] Required := by
  refine priced 16 [(1,p 0xd9aa495250712830841478c41852082902),(1,p 0xa94a4894202908),(2,p 0xa94a4894202108),(1,p 0x14a5094202108)] ?_
  decide +kernel

theorem step128010 : Forces 14 118 13 [3,1,0,12,10,11,7,0,5,0,9,6,2] [] Required := by
  refine priced 9999 [(333,p 0x6cd524b9483894184a0a2c518828c2),(667,p 0x6cd524a928389418420a2c518828c2),(333,p 0x294a26420e1c318818c2)] ?_
  decide +kernel

theorem step128011 : Forces 14 118 13 [3,1,0,0,10,11,7,12,5,0,9,6,2] [] Required := by
  refine collision 7 9 10 13 17 ?_
  decide +kernel

theorem step128012 : Forces 14 118 13 [3,1,0,0,10,11,7,0,5,12,9,6,2] [] Required := by
  refine collision 8 10 10 13 17 ?_
  decide +kernel

theorem step79967 : Forces 14 118 12 [3,1,0,0,10,11,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step128008 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step128009⟩, step128010⟩, True.intro⟩, True.intro⟩, True.intro⟩, step128011⟩, True.intro⟩, step128012⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79968 : Forces 14 118 12 [3,1,0,0,10,0,7,11,5,0,9,6,2] [] Required := by
  refine priced 9999 [(833,p 0x1b354916a40a51c990628f2c518828c2),(834,p 0xa52878c628b1c318818c2)] ?_
  decide +kernel

theorem step79969 : Forces 14 118 12 [3,1,0,0,10,0,7,0,5,11,9,6,2] [] Required := by
  refine priced 58 [(4,p 0x5ca41c990628f34518828c2),(2,p 0x54941c88e628d24418820c2),(2,p 0x4c841c78c62891c318818c2)] ?_
  decide +kernel

theorem step41795 : Forces 14 118 11 [3,1,0,0,10,0,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step79964 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79965⟩, step79966⟩, True.intro⟩, step79967⟩, True.intro⟩, step79968⟩, True.intro⟩, step79969⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step41796 : Forces 14 118 11 [3,1,0,0,0,10,7,0,5,0,9,6,2] [] Required := by
  refine collision 5 7 10 13 17 ?_
  decide +kernel

theorem step41797 : Forces 14 118 11 [3,1,0,0,0,0,7,10,5,0,9,6,2] [] Required := by
  refine collision 6 8 10 13 17 ?_
  decide +kernel

theorem step41798 : Forces 14 118 11 [3,1,0,0,0,0,7,0,5,10,9,6,2] [] Required := by
  refine collision 8 10 10 12 15 ?_
  decide +kernel

theorem step22301 : Forces 14 118 10 [3,1,0,0,0,0,7,0,5,0,9,6,2] [] Required := by
  refine splitGap ?_ step41792 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41793⟩, step41794⟩, step41795⟩, step41796⟩, True.intro⟩, step41797⟩, True.intro⟩, step41798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step12074 : Forces 14 118 9 [3,1,0,0,0,0,7,0,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step22294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22295⟩, step22296⟩, step22297⟩, step22298⟩, True.intro⟩, step22299⟩, True.intro⟩, step22300⟩, step22301⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5205 : Forces 14 118 8 [3,1,0,0,0,0,7,0,5,0,0,6,2] [] Required := by
  refine advance 11 13 ?_ step12074
  decide +kernel

theorem step22302 : Forces 14 118 10 [3,1,0,0,0,0,0,7,5,0,0,6,2] [9] Required := by
  refine priced 58 [(4,p 0x1b6cd5245a9055344f34518828c2),(2,p 0x1b6ca52452904d13cd24418820c2),(2,p 0x36529444f3491c318818c2)] ?_
  decide +kernel

theorem step22303 : Forces 14 118 10 [3,1,9,0,0,0,0,7,5,0,0,6,2] [] Required := by
  refine priced 9999 [(208,p 0xdb66a9235482a9a678c41862083102),(417,p 0xdb66a9235482a9a668c41852082902),(208,p 0xdaa529229482689a58841842082102),(105,p 0x6d529492679a58841842082102),(520,p 0x1b54a52499e6962106),(417,p 0x318c)] ?_
  decide +kernel

theorem step22304 : Forces 14 118 10 [3,1,0,9,0,0,0,7,5,0,0,6,2] [] Required := by
  refine priced 9997 [(588,p 0xdb66a9235482a9a6394834618828c2),(588,p 0xdae529229482689a294824418820c2),(589,p 0xb5ac79a294a)] ?_
  decide +kernel

theorem step22305 : Forces 14 118 10 [3,1,0,0,9,0,0,7,5,0,0,6,2] [] Required := by
  refine priced 10003 [(333,p 0xdb66a9235482a992628f34618830c2),(445,p 0xdb66a922d482a992628f2c518828c2),(28,p 0xdb65a92294826990628d2c518828c2),(27,p 0x1b294a2678c628b1c318818c2),(361,p 0x1b294a2268c628b1c318818c2),(195,p 0x5ca52888c63091c318818c2)] ?_
  decide +kernel

theorem step41799 : Forces 14 118 11 [3,1,0,0,0,9,0,7,5,0,0,6,2] [10] Required := by
  refine priced 58 [(4,p 0xdb66a922d482a49cc44f34518828c2),(2,p 0xdb6529229482641cc3cd24418820c2),(2,p 0x1b294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step41800 : Forces 14 118 11 [3,1,10,0,0,9,0,7,5,0,0,6,2] [] Required := by
  refine priced 1 [(1,p 0x2e52941ce7162108)] ?_
  decide +kernel

theorem step41801 : Forces 14 118 11 [3,1,0,10,0,9,0,7,5,0,0,6,2] [] Required := by
  refine priced 10005 [(278,p 0x6db35491aa41728e626414834618830c2),(278,p 0x6db35491aa41524e626414834618830c2),(555,p 0x6d7294914a41320e61a294824418820c2)] ?_
  decide +kernel

theorem step41802 : Forces 14 118 11 [3,1,0,0,10,9,0,7,5,0,0,6,2] [] Required := by
  refine priced 10003 [(741,p 0x6db35491aa41524e612728f34618830c2),(370,p 0x6ca52888e73091c318818c2)] ?_
  decide +kernel

theorem step41803 : Forces 14 118 11 [3,1,0,0,0,9,10,7,5,0,0,6,2] [] Required := by
  refine priced 9999 [(196,p 0x6db35491aa40b51c528c4d334618830c2),(196,p 0x36d98a48a520528e44d24418820c2),(490,p 0x1b6ca52452903cd24418820c2),(294,p 0x1b5ca52452903cd24418820c2),(589,p 0xdaa529234b1c318818c2)] ?_
  decide +kernel

theorem step41804 : Forces 14 118 11 [3,1,0,0,0,9,0,7,5,10,0,6,2] [] Required := by
  refine priced 10002 [(309,p 0x6cd5a86ad235682e51cc4cf34618830c2),(103,p 0x6cd5a86ad235682a51cc4cf34618828c2),(103,p 0x6cd5a86ad235682a51cc44d34618828c2),(104,p 0x6cd5a86ad22d682a51cc44d34618828c2),(412,p 0x1b356a2641cc3cd24418820c2),(206,p 0x1ce70e18c4)] ?_
  decide +kernel

theorem step79970 : Forces 14 118 12 [3,1,0,0,0,9,0,7,5,0,10,6,2] [11] Required := by
  refine priced 58 [(4,p 0x366a922d482a49cc44f34518828c2),(2,p 0x36529229482641cc3cd24418820c2),(2,p 0x294a2239cc3491c318818c2)] ?_
  decide +kernel

theorem step79971 : Forces 14 118 12 [3,1,11,0,0,9,0,7,5,0,10,6,2] [] Required := by
  refine collision 1 3 7 9 12 ?_
  decide +kernel

theorem step158294 : Forces 14 118 14 [3,1,0,11,0,9,0,7,5,0,10,6,2] [13] Required := by
  refine priced 58 [(4,p 0x1b354916a41524e622394834518828c2),(2,p 0x1b294914a41320e61e314824418820c2),(2,p 0x5294447398314a1c318818c2)] ?_
  decide +kernel

theorem step158295 : Forces 14 118 14 [3,1,13,11,0,9,0,7,5,0,10,6,2] [] Required := by
  refine priced 9996 [(106,p 0xd9aa48d520a92731320a40c51862883142),(532,p 0xd9aa48d520a9273111ca40c51852882942),(851,p 0xa94a4931ce61a2948)] ?_
  decide +kernel

theorem step158296 : Forces 14 118 14 [3,1,0,11,13,9,0,7,5,0,10,6,2] [] Required := by
  refine priced 9999 [(769,p 0xd9aa48d520a92730939439c834618830c2),(257,p 0x39ce1c318818c2)] ?_
  decide +kernel

theorem step172463 : Forces 14 118 15 [3,1,0,11,0,9,13,7,5,0,10,6,2] [14] Required := by
  refine priced 58 [(4,p 0x6cd5245a90294722394834518828c2),(2,p 0x36529229481e314824418820c2),(2,p 0xa528314a1c318818c2)] ?_
  decide +kernel

theorem step172464 : Forces 14 118 15 [3,1,14,11,0,9,13,7,5,0,10,6,2] [] Required := by
  refine collision 0 3 10 13 18 ?_
  decide +kernel

theorem step172465 : Forces 14 118 15 [3,1,0,11,14,9,13,7,5,0,10,6,2] [] Required := by
  refine collision 3 5 6 9 25 ?_
  decide +kernel

theorem step172466 : Forces 14 118 15 [3,1,0,11,0,9,13,7,5,14,10,6,2] [] Required := by
  refine collision 5 8 8 11 29 ?_
  decide +kernel

theorem step158297 : Forces 14 118 14 [3,1,0,11,0,9,13,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step172463 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step172464⟩, True.intro⟩, step172465⟩, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step172466⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step158298 : Forces 14 118 14 [3,1,0,11,0,9,0,7,5,13,10,6,2] [] Required := by
  refine collision 8 10 10 13 18 ?_
  decide +kernel

theorem step128013 : Forces 14 118 13 [3,1,0,11,0,9,0,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step158294 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step158295⟩, True.intro⟩, step158296⟩, True.intro⟩, step158297⟩, True.intro⟩, True.intro⟩, step158298⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step79972 : Forces 14 118 12 [3,1,0,11,0,9,0,7,5,0,10,6,2] [] Required := by
  refine advance 7 9 ?_ step128013
  decide +kernel

theorem step79973 : Forces 14 118 12 [3,1,0,0,11,9,0,7,5,0,10,6,2] [] Required := by
  refine priced 10003 [(741,p 0x1b35491aa41524e612728f34618830c2),(370,p 0xa52888e73091c318818c2)] ?_
  decide +kernel

theorem step79974 : Forces 14 118 12 [3,1,0,0,0,9,11,7,5,0,10,6,2] [] Required := by
  refine collision 6 8 10 13 18 ?_
  decide +kernel

theorem step79975 : Forces 14 118 12 [3,1,0,0,0,9,0,7,5,11,10,6,2] [] Required := by
  refine collision 8 10 10 12 16 ?_
  decide +kernel

theorem step41805 : Forces 14 118 11 [3,1,0,0,0,9,0,7,5,0,10,6,2] [] Required := by
  refine splitGap ?_ step79970 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step79971⟩, step79972⟩, step79973⟩, True.intro⟩, step79974⟩, True.intro⟩, True.intro⟩, step79975⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22306 : Forces 14 118 10 [3,1,0,0,0,9,0,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step41799 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step41800⟩, step41801⟩, step41802⟩, True.intro⟩, step41803⟩, True.intro⟩, True.intro⟩, step41804⟩, step41805⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step22307 : Forces 14 118 10 [3,1,0,0,0,0,9,7,5,0,0,6,2] [] Required := by
  refine priced 10001 [(175,p 0xdb66a92354818a3954d134518828c2),(176,p 0xdb66a922d4814a3934cf2c518828c2),(351,p 0xdb66a92294814a39344f2c518828c2),(526,p 0x36a94a49134b24318818c2),(351,p 0x36a94a48f2cb24318818c2)] ?_
  decide +kernel

theorem step22308 : Forces 14 118 10 [3,1,0,0,0,0,0,7,5,9,0,6,2] [] Required := by
  refine priced 12 [(1,p 0xd9ab50d5a46ad05554cf34518828c2)] ?_
  decide +kernel

theorem step22309 : Forces 14 118 10 [3,1,0,0,0,0,0,7,5,0,9,6,2] [] Required := by
  refine priced 9999 [(769,p 0x6cd5246a905534cf2c518828c2),(1539,p 0x1e69648e18c4)] ?_
  decide +kernel

theorem step12075 : Forces 14 118 9 [3,1,0,0,0,0,0,7,5,0,0,6,2] [] Required := by
  refine splitGap ?_ step22302 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step22303⟩, step22304⟩, step22305⟩, step22306⟩, step22307⟩, True.intro⟩, True.intro⟩, step22308⟩, step22309⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5206 : Forces 14 118 8 [3,1,0,0,0,0,0,7,5,0,0,6,2] [] Required := by
  refine advance 11 13 ?_ step12075
  decide +kernel

theorem step5207 : Forces 14 118 8 [3,1,0,0,0,0,0,0,5,7,0,6,2] [] Required := by
  refine priced 9998 [(833,p 0x1b356a1ab49755344f34518828c2),(139,p 0x1b356a1ab4955533cb24418820c2),(139,p 0x1ab59344f3491c318818c2),(139,p 0xf18c60e18c4)] ?_
  decide +kernel

end Pure14L118
