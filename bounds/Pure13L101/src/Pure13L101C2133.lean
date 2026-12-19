import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1322 : Forces 13 101 5 [2,3,0,0,0,1,0,0,0,0,0,0] [4] Required := by
  refine priced 18 [(1,p 0xcb2cb2ca649cc44f2c518828c2),(1,p 0xcb2cb29a641cc3cd24418820c2),(1,p 0xcb2ca69a239cc34b1c318818c2),(6,p 0x6318)] ?_
  decide +kernel

theorem step1323 : Forces 13 101 5 [2,3,4,0,0,1,0,0,0,0,0,0] [] Required := by
  refine priced 10002 [(244,p 0x65965965324e62678e41862083102),(488,p 0x6596595d324e62268c41842082102),(366,p 0x6596554d120e61e48841842082102),(122,p 0x196595534483987922106),(487,p 0x196595533c73986922106),(732,p 0x325ad6)] ?_
  decide +kernel

theorem step1324 : Forces 13 101 5 [2,3,0,4,0,1,0,0,0,0,0,0] [] Required := by
  refine priced 10003 [(256,p 0x65965965524e622414834618830c2),(52,p 0x65965965524e622414834518820c2),(769,p 0x65965955320e61e394824418820c2),(154,p 0x65965955120e61a314824418820c2),(154,p 0x6596534d120e61a314824418820c2),(307,p 0x64c5ac4210),(770,p 0x325ad6)] ?_
  decide +kernel

theorem step1325 : Forces 13 101 5 [2,3,0,0,4,1,0,0,0,0,0,0] [] Required := by
  refine collision 0 2 4 6 5 ?_
  decide +kernel

theorem step1326 : Forces 13 101 5 [2,3,0,0,0,1,4,0,0,0,0,0] [] Required := by
  refine collision 0 2 5 7 5 ?_
  decide +kernel

theorem step1327 : Forces 13 101 5 [2,3,0,0,0,1,0,4,0,0,0,0] [] Required := by
  refine priced 10000 [(345,p 0x65965931282a51cc45134618830c2),(345,p 0x65965931282649cc44d34418820c2),(344,p 0x65965729282241cc3cd24418820c2),(345,p 0x65965325282241cc3491c318818c2),(1380,p 0x325ad6)] ?_
  decide +kernel

theorem step1328 : Forces 13 101 5 [2,3,0,0,0,1,0,0,4,0,0,0] [] Required := by
  refine priced 10002 [(238,p 0x65964c524caa51cc4cf34618830c2),(119,p 0x65964c524ca649cc4cf34618830c2),(595,p 0x65964c524aa649cc3cd24418820c2),(238,p 0x65964c5249a641cc3cd24418820c2),(120,p 0x65964c52499e39cc3cd1c318818c2),(119,p 0xc98b58629418c6),(238,p 0x64c5ac18c6),(119,p 0x3262d6)] ?_
  decide +kernel

theorem step1329 : Forces 13 101 5 [2,3,0,0,0,1,0,0,0,4,0,0] [] Required := by
  refine priced 10000 [(261,p 0x659316a32cae59cc4d134618830c2),(131,p 0x659316a32caa51cc4cf34618830c2),(262,p 0x659316a32aa641cc3cd24418820c2),(392,p 0x659316a2eaa241cc3cd24418820c2),(65,p 0x659316a2e9a241cc3cd24418820c2),(327,p 0x6592d6a2689e39cc3491c318818c2),(1503,p 0x325ad6),(3464,p 0x6318)] ?_
  decide +kernel

theorem step1330 : Forces 13 101 5 [2,3,0,0,0,1,0,0,0,0,4,0] [] Required := by
  refine priced 10000 [(261,p 0x64c62ccb2cae59cc4d134618830c2),(131,p 0x64c62ccb2caa51cc4cf34618830c2),(262,p 0x64c62ccb2aa641cc3cd24418820c2),(392,p 0x64c62ccaeaa241cc3cd24418820c2),(65,p 0x64c62ccae9a241cc3cd24418820c2),(327,p 0x64c62cba689e39cc3491c318818c2),(4967,p 0x6318)] ?_
  decide +kernel

theorem step9851 : Forces 13 101 7 [2,3,0,0,0,1,0,0,0,0,0,4] [6] Required := by
  refine priced 18 [(1,p 0x32cb2ca649cc44f2c518828c2),(1,p 0x32cb29a641cc3cd24418820c2),(1,p 0x32ca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step9852 : Forces 13 101 7 [2,3,6,0,0,1,0,0,0,0,0,4] [] Required := by
  refine priced 10000 [(349,p 0x1965965528e62278c41862083102),(116,p 0x1965965324e62268c41862083102),(465,p 0xcb2aa688e730d24420c2104),(698,p 0xcaeaa688e730d24420c2104),(581,p 0x1955344f1ce61a2108),(582,p 0x1955344739c294a)] ?_
  decide +kernel

theorem step9853 : Forces 13 101 7 [2,3,0,6,0,1,0,0,0,0,0,4] [] Required := by
  refine priced 9997 [(333,p 0x1965965528e622414834618830c2),(167,p 0x196595d324e622394824418820c2),(333,p 0x1965955320e61e314824418820c2),(167,p 0x1965755120e61e314824418820c2),(333,p 0x196574d120e61e314824418820c2)] ?_
  decide +kernel

theorem step9854 : Forces 13 101 7 [2,3,0,0,6,1,0,0,0,0,0,4] [] Required := by
  refine priced 10003 [(667,p 0x1965965524e612728f34618830c2),(666,p 0x196554d11ce60e728b1c318818c2),(667,p 0x325294)] ?_
  decide +kernel

theorem step9855 : Forces 13 101 7 [2,3,0,0,0,1,6,0,0,0,0,4] [] Required := by
  refine priced 10007 [(60,p 0x1965964c41c620c55344818840c2),(119,p 0x1965964c41c620c5513c718838c2),(138,p 0x196594c941c420c44f24418820c2),(774,p 0x196594c941c420c3cd24418820c2),(139,p 0x196554c841c420c3cd24418820c2),(278,p 0x196554c841c420c3c91c318818c2)] ?_
  decide +kernel

theorem step21295 : Forces 13 101 8 [2,3,0,0,0,1,0,6,0,0,0,4] [7] Required := by
  refine priced 18 [(1,p 0x1965931282649cc44f2c518828c2),(1,p 0x1965925282641cc3cd24418820c2),(1,p 0x1965325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step21296 : Forces 13 101 8 [2,3,7,0,0,1,0,6,0,0,0,4] [] Required := by
  refine priced 10003 [(667,p 0xcb2c98941528e62278c41862083102),(666,p 0x32caa4a504483986922106)] ?_
  decide +kernel

theorem step21297 : Forces 13 101 8 [2,3,0,7,0,1,0,6,0,0,0,4] [] Required := by
  refine priced 80 [(1,p 0xcb2c98941728e622414834618828c2),(3,p 0xcb2c98941524e622414834618828c2),(4,p 0xcb2c94941320e61e314824418820c2),(2,p 0xcb2a92941120e61a314824418820c2),(2,p 0x64a52839ce)] ?_
  decide +kernel

theorem step21298 : Forces 13 101 8 [2,3,0,0,7,1,0,6,0,0,0,4] [] Required := by
  refine priced 10004 [(690,p 0xcb2c98941528e612729134618830c2),(344,p 0x6594c94a088e73091c318818c2),(345,p 0x65525290e18c4),(1035,p 0x325294)] ?_
  decide +kernel

theorem step21299 : Forces 13 101 8 [2,3,0,0,0,1,7,6,0,0,0,4] [] Required := by
  refine priced 9998 [(360,p 0xcb2c98940c49c624c5513c618830c2),(451,p 0xcb2a92940949c4a4c3cd24418820c2),(540,p 0x32ca64a5034b1c318818c2),(181,p 0x195494a448e18c4),(630,p 0x19294a1218c6)] ?_
  decide +kernel

theorem step21300 : Forces 13 101 8 [2,3,0,0,0,1,0,6,7,0,0,4] [] Required := by
  refine priced 10003 [(556,p 0xcb2629231482a51cc4cd34618830c2),(555,p 0xcb2629229482649cc3cd24418820c2)] ?_
  decide +kernel

theorem step21301 : Forces 13 101 8 [2,3,0,0,0,1,0,6,0,7,0,4] [] Required := by
  refine priced 10000 [(167,p 0xc98b51931282e59cc4d134618830c2),(333,p 0xc98b51931282a51cc44f34618830c2),(500,p 0xc98b51729282241cc3cd24418820c2),(333,p 0xc98b51525282241cc3491c318818c2)] ?_
  decide +kernel

theorem step48609 : Forces 13 101 9 [2,3,0,0,0,1,0,6,0,0,7,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step48610 : Forces 13 101 9 [2,3,8,0,0,1,0,6,0,0,7,4] [] Required := by
  refine collision 1 3 10 12 11 ?_
  decide +kernel

theorem step48611 : Forces 13 101 9 [2,3,0,8,0,1,0,6,0,0,7,4] [] Required := by
  refine priced 10000 [(333,p 0x32c98941528e622414834618830c2),(134,p 0x32c96941324e622394824418820c2),(66,p 0x32c94941324e622394824418820c2),(134,p 0x32c94941324e61e314824418820c2),(600,p 0x32b94941120e61e314824418820c2),(66,p 0x32a92941120e61a314824418820c2)] ?_
  decide +kernel

theorem step48612 : Forces 13 101 9 [2,3,0,0,8,1,0,6,0,0,7,4] [] Required := by
  refine priced 9998 [(625,p 0x32c98941528e612729134618830c2),(156,p 0x32c98941324e610728d24418820c2),(104,p 0x32a92941120e610728d1c318818c2),(1250,p 0xa52818c6)] ?_
  decide +kernel

theorem step48613 : Forces 13 101 9 [2,3,0,0,0,1,8,6,0,0,7,4] [] Required := by
  refine priced 9 [(1,p 0x32b94940949c4a4c44d24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step48614 : Forces 13 101 9 [2,3,0,0,0,1,0,6,8,0,7,4] [] Required := by
  refine priced 10002 [(556,p 0x32629231482a51cc44d34618830c2),(555,p 0x32629229482649cc44d24418820c2)] ?_
  decide +kernel

theorem step99190 : Forces 13 101 10 [2,3,0,0,0,1,0,6,0,8,7,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step99191 : Forces 13 101 10 [2,3,9,0,0,1,0,6,0,8,7,4] [] Required := by
  refine priced 10001 [(294,p 0xc98941528e62278c41862083102),(882,p 0xb94941120e61e68841842082102),(295,p 0xb94941120e61a2108),(588,p 0x12948f1ce61a2108)] ?_
  decide +kernel

theorem step99192 : Forces 13 101 10 [2,3,0,9,0,1,0,6,0,8,7,4] [] Required := by
  refine priced 10003 [(278,p 0xc98941528e622414834618830c2),(278,p 0xc96941324e622394824418820c2),(833,p 0xb94941120e61e314824418820c2)] ?_
  decide +kernel

theorem step99193 : Forces 13 101 10 [2,3,0,0,9,1,0,6,0,8,7,4] [] Required := by
  refine priced 10004 [(667,p 0xc98941528e612729134618830c2),(333,p 0x5494a078e73091c318818c2),(333,p 0x94a478e73091c318818c2)] ?_
  decide +kernel

theorem step99194 : Forces 13 101 10 [2,3,0,0,0,1,9,6,0,8,7,4] [] Required := by
  refine collision 6 8 9 11 15 ?_
  decide +kernel

theorem step99195 : Forces 13 101 10 [2,3,0,0,0,1,0,6,9,8,7,4] [] Required := by
  refine collision 7 9 9 11 15 ?_
  decide +kernel

theorem step48615 : Forces 13 101 9 [2,3,0,0,0,1,0,6,0,8,7,4] [] Required := by
  refine splitGap ?_ step99190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99191⟩, step99192⟩, step99193⟩, True.intro⟩, step99194⟩, True.intro⟩, step99195⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21302 : Forces 13 101 8 [2,3,0,0,0,1,0,6,0,0,7,4] [] Required := by
  refine splitGap ?_ step48609 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48610⟩, step48611⟩, step48612⟩, True.intro⟩, step48613⟩, True.intro⟩, step48614⟩, step48615⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9856 : Forces 13 101 7 [2,3,0,0,0,1,0,6,0,0,0,4] [] Required := by
  refine splitGap ?_ step21295 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21296⟩, step21297⟩, step21298⟩, True.intro⟩, step21299⟩, True.intro⟩, step21300⟩, step21301⟩, step21302⟩, True.intro⟩
  decide +kernel

theorem step9857 : Forces 13 101 7 [2,3,0,0,0,1,0,0,6,0,0,4] [] Required := by
  refine priced 10000 [(421,p 0x1964c524caa51cc4cf34618830c2),(211,p 0x1964c524aa649cc3cd24418820c2),(105,p 0x1964c524aa641cc3cd24418820c2),(316,p 0x1964c5249a641cc3cd24418820c2),(105,p 0x1964c5249a241cc3cd24418818c2),(210,p 0x195ca52499e39cc3491c318818c2)] ?_
  decide +kernel

theorem step9858 : Forces 13 101 7 [2,3,0,0,0,1,0,0,0,6,0,4] [] Required := by
  refine priced 5 [(1,p 0x19316a2eaa241cc3cd24418818c2)] ?_
  decide +kernel

theorem step21303 : Forces 13 101 8 [2,3,0,0,0,1,0,0,0,0,6,4] [7] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step21304 : Forces 13 101 8 [2,3,7,0,0,1,0,0,0,0,6,4] [] Required := by
  refine collision 1 3 10 12 10 ?_
  decide +kernel

theorem step48616 : Forces 13 101 9 [2,3,0,7,0,1,0,0,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step48617 : Forces 13 101 9 [2,3,8,7,0,1,0,0,0,0,6,4] [] Required := by
  refine priced 9999 [(106,p 0x32cb299273111ca40c51862883142),(264,p 0x32cb2992731118a40c51862882942),(582,p 0x6594d320e61e3148),(53,p 0x6594d120e61e3148),(318,p 0x194d3448398314a),(952,p 0x174d33c7398314a)] ?_
  decide +kernel

theorem step48618 : Forces 13 101 9 [2,3,0,7,8,1,0,0,0,0,6,4] [] Required := by
  refine priced 9998 [(769,p 0x32cb2a92730839441c83c618830c2),(385,p 0xba689e39cc)] ?_
  decide +kernel

theorem step48619 : Forces 13 101 9 [2,3,0,7,0,1,8,0,0,0,6,4] [] Required := by
  refine priced 25 [(1,p 0x32caa4a0e25061e39482c418820c2),(2,p 0x32caa4a0e21061e394824418820c2),(1,p 0x32aa6420e21061e394824418820c2),(2,p 0x4210)] ?_
  decide +kernel

theorem step99196 : Forces 13 101 10 [2,3,0,7,0,1,0,8,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step99197 : Forces 13 101 10 [2,3,9,7,0,1,0,8,0,0,6,4] [] Required := by
  refine priced 10004 [(556,p 0x1964c4a099273111ca40c51862882942),(1666,p 0xca64a50447398314a),(1111,p 0x4a52)] ?_
  decide +kernel

theorem step99198 : Forces 13 101 10 [2,3,0,7,9,1,0,8,0,0,6,4] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step99199 : Forces 13 101 10 [2,3,0,7,0,1,9,8,0,0,6,4] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step99200 : Forces 13 101 10 [2,3,0,7,0,1,0,8,9,0,6,4] [] Required := by
  refine priced 10003 [(556,p 0x19314918a41528e622394834618830c2),(416,p 0x19314916a41324e61e314824418820c2),(139,p 0xc94a49324e61e314824418820c2)] ?_
  decide +kernel

theorem step252464 : Forces 13 101 12 [2,3,0,7,0,1,0,8,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252465 : Forces 13 101 12 [2,3,11,7,0,1,0,8,0,9,6,4] [] Required := by
  refine priced 10000 [(217,p 0x64c4a0990730f18a40c51862882942),(870,p 0xc92941320e61e3148),(217,p 0xc92941120e61a3148),(870,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step252466 : Forces 13 101 12 [2,3,0,7,11,1,0,8,0,9,6,4] [] Required := by
  refine collision 3 6 9 12 19 ?_
  decide +kernel

theorem step252467 : Forces 13 101 12 [2,3,0,7,0,1,11,8,0,9,6,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step252468 : Forces 13 101 12 [2,3,0,7,0,1,0,8,11,9,6,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step165244 : Forces 13 101 11 [2,3,0,7,0,1,0,8,0,9,6,4] [] Required := by
  refine splitGap ?_ step252464 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252465⟩, True.intro⟩, step252466⟩, True.intro⟩, step252467⟩, True.intro⟩, step252468⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99201 : Forces 13 101 10 [2,3,0,7,0,1,0,8,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step165244
  decide +kernel

theorem step48620 : Forces 13 101 9 [2,3,0,7,0,1,0,8,0,0,6,4] [] Required := by
  refine splitGap ?_ step99196 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99197⟩, True.intro⟩, step99198⟩, True.intro⟩, step99199⟩, True.intro⟩, step99200⟩, step99201⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48621 : Forces 13 101 9 [2,3,0,7,0,1,0,0,8,0,6,4] [] Required := by
  refine priced 42 [(2,p 0x32629265528e622394834618830c2),(1,p 0x3262925d324e61e394824418820c2),(2,p 0x3262924d320e61e314824418820c2)] ?_
  decide +kernel

theorem step99202 : Forces 13 101 10 [2,3,0,7,0,1,0,0,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1965324e62239482c518828c2),(1,p 0x194d320e61e314824418820c2),(1,p 0x134d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step99203 : Forces 13 101 10 [2,3,9,7,0,1,0,0,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step99204 : Forces 13 101 10 [2,3,0,7,9,1,0,0,0,8,6,4] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step99205 : Forces 13 101 10 [2,3,0,7,0,1,9,0,0,8,6,4] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step252469 : Forces 13 101 12 [2,3,0,7,0,1,0,9,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252470 : Forces 13 101 12 [2,3,11,7,0,1,0,9,0,8,6,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step252471 : Forces 13 101 12 [2,3,0,7,11,1,0,9,0,8,6,4] [] Required := by
  refine collision 3 5 9 12 18 ?_
  decide +kernel

theorem step252472 : Forces 13 101 12 [2,3,0,7,0,1,11,9,0,8,6,4] [] Required := by
  refine priced 10002 [(833,p 0x64a4a04a4e252622394824418820c2),(834,p 0x1725281e314824418820c2)] ?_
  decide +kernel

theorem step252473 : Forces 13 101 12 [2,3,0,7,0,1,0,9,11,8,6,4] [] Required := by
  refine priced 10003 [(208,p 0x172ce622414834618830c2),(209,p 0x1324e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step165245 : Forces 13 101 11 [2,3,0,7,0,1,0,9,0,8,6,4] [] Required := by
  refine splitGap ?_ step252469 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252470⟩, True.intro⟩, step252471⟩, True.intro⟩, step252472⟩, True.intro⟩, step252473⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99206 : Forces 13 101 10 [2,3,0,7,0,1,0,9,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step165245
  decide +kernel

theorem step99207 : Forces 13 101 10 [2,3,0,7,0,1,0,0,9,8,6,4] [] Required := by
  refine priced 10002 [(278,p 0x5d324e622394824418820c2),(1389,p 0x55120e61e314824418820c2),(277,p 0x44f1ce61a3148)] ?_
  decide +kernel

theorem step48622 : Forces 13 101 9 [2,3,0,7,0,1,0,0,0,8,6,4] [] Required := by
  refine splitGap ?_ step99202 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99203⟩, True.intro⟩, step99204⟩, True.intro⟩, step99205⟩, step99206⟩, step99207⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21305 : Forces 13 101 8 [2,3,0,7,0,1,0,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step48616 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48617⟩, True.intro⟩, step48618⟩, True.intro⟩, step48619⟩, step48620⟩, step48621⟩, step48622⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21306 : Forces 13 101 8 [2,3,0,0,7,1,0,0,0,0,6,4] [] Required := by
  refine priced 10005 [(541,p 0x65965324e612728f34618830c2),(135,p 0x65955120e60e728d24418818c2),(675,p 0x6574d120e60e728d1c318818c2),(90,p 0x32ba678e73091c318818c2),(181,p 0x2e9a278e73091c318818c2)] ?_
  decide +kernel

theorem step21307 : Forces 13 101 8 [2,3,0,0,0,1,7,0,0,0,6,4] [] Required := by
  refine priced 10003 [(159,p 0x65964b41c5a0c4d13c718838c2),(317,p 0x65954941c4a0c44f24418820c2),(794,p 0x6594c941c420c3cd24418820c2),(317,p 0x65344841c420c3c91c318818c2)] ?_
  decide +kernel

theorem step48623 : Forces 13 101 9 [2,3,0,0,0,1,0,7,0,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step48624 : Forces 13 101 9 [2,3,8,0,0,1,0,7,0,0,6,4] [] Required := by
  refine priced 10004 [(417,p 0x32c98941324e62268c41862083102),(833,p 0x32a92941120e61a48841842082102),(1458,p 0x2e992940f1ce61a2108),(209,p 0x992940f1ce61a2108)] ?_
  decide +kernel

theorem step99208 : Forces 13 101 10 [2,3,0,8,0,1,0,7,0,0,6,4] [9] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step99209 : Forces 13 101 10 [2,3,9,8,0,1,0,7,0,0,6,4] [] Required := by
  refine priced 10004 [(556,p 0x1964c4a099273111ca40c51862882942),(1666,p 0xca64a50447398314a),(1111,p 0x4a52)] ?_
  decide +kernel

theorem step99210 : Forces 13 101 10 [2,3,0,8,9,1,0,7,0,0,6,4] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step99211 : Forces 13 101 10 [2,3,0,8,0,1,9,7,0,0,6,4] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step99212 : Forces 13 101 10 [2,3,0,8,0,1,0,7,9,0,6,4] [] Required := by
  refine priced 10003 [(556,p 0x19314918a41528e622394834618830c2),(416,p 0x19314916a41324e61e314824418820c2),(139,p 0xc94a49324e61e314824418820c2)] ?_
  decide +kernel

theorem step252474 : Forces 13 101 12 [2,3,0,8,0,1,0,7,0,9,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252475 : Forces 13 101 12 [2,3,11,8,0,1,0,7,0,9,6,4] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step252476 : Forces 13 101 12 [2,3,0,8,11,1,0,7,0,9,6,4] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step252477 : Forces 13 101 12 [2,3,0,8,0,1,11,7,0,9,6,4] [] Required := by
  refine collision 5 8 9 12 19 ?_
  decide +kernel

theorem step252478 : Forces 13 101 12 [2,3,0,8,0,1,0,7,11,9,6,4] [] Required := by
  refine priced 10003 [(208,p 0x172ce622414834618830c2),(209,p 0x1324e622414834618830c2),(833,p 0x1320e61e314824418820c2)] ?_
  decide +kernel

theorem step165246 : Forces 13 101 11 [2,3,0,8,0,1,0,7,0,9,6,4] [] Required := by
  refine splitGap ?_ step252474 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252475⟩, True.intro⟩, step252476⟩, True.intro⟩, step252477⟩, True.intro⟩, step252478⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99213 : Forces 13 101 10 [2,3,0,8,0,1,0,7,0,9,6,4] [] Required := by
  refine advance 10 12 ?_ step165246
  decide +kernel

theorem step48625 : Forces 13 101 9 [2,3,0,8,0,1,0,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step99208 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99209⟩, True.intro⟩, step99210⟩, True.intro⟩, step99211⟩, True.intro⟩, step99212⟩, step99213⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48626 : Forces 13 101 9 [2,3,0,0,8,1,0,7,0,0,6,4] [] Required := by
  refine priced 10004 [(667,p 0x32c98941528e612729134618830c2),(666,p 0x194c94a078e73091c318818c2),(667,p 0x5294)] ?_
  decide +kernel

theorem step48627 : Forces 13 101 9 [2,3,0,0,0,1,8,7,0,0,6,4] [] Required := by
  refine priced 9 [(1,p 0x32b94940949c4a4c44d24418820c2),(1,p 0xca64a5034b1c318818c2)] ?_
  decide +kernel

theorem step48628 : Forces 13 101 9 [2,3,0,0,0,1,0,7,8,0,6,4] [] Required := by
  refine priced 9999 [(392,p 0x32629231482a51cc4cf34618830c2),(98,p 0x32629231482649cc44d34618830c2),(539,p 0x3262922d482649cc3cd24418820c2),(49,p 0x325a9229482649cc3cd24418820c2),(197,p 0x294a1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step99214 : Forces 13 101 10 [2,3,0,0,0,1,0,7,0,8,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step99215 : Forces 13 101 10 [2,3,9,0,0,1,0,7,0,8,6,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step252479 : Forces 13 101 12 [2,3,0,9,0,1,0,7,0,8,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252480 : Forces 13 101 12 [2,3,11,9,0,1,0,7,0,8,6,4] [] Required := by
  refine collision 1 3 9 11 14 ?_
  decide +kernel

theorem step252481 : Forces 13 101 12 [2,3,0,9,11,1,0,7,0,8,6,4] [] Required := by
  refine priced 9998 [(556,p 0x64c4a0a94730939441c834618830c2),(277,p 0x64c4a0992730839441c834618830c2)] ?_
  decide +kernel

theorem step252482 : Forces 13 101 12 [2,3,0,9,0,1,11,7,0,8,6,4] [] Required := by
  refine collision 6 8 9 12 18 ?_
  decide +kernel

theorem step252483 : Forces 13 101 12 [2,3,0,9,0,1,0,7,11,8,6,4] [] Required := by
  refine collision 7 9 9 12 18 ?_
  decide +kernel

theorem step165247 : Forces 13 101 11 [2,3,0,9,0,1,0,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step252479 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252480⟩, True.intro⟩, step252481⟩, True.intro⟩, step252482⟩, True.intro⟩, step252483⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99216 : Forces 13 101 10 [2,3,0,9,0,1,0,7,0,8,6,4] [] Required := by
  refine advance 10 12 ?_ step165247
  decide +kernel

theorem step99217 : Forces 13 101 10 [2,3,0,0,9,1,0,7,0,8,6,4] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step99218 : Forces 13 101 10 [2,3,0,0,0,1,9,7,0,8,6,4] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step99219 : Forces 13 101 10 [2,3,0,0,0,1,0,7,9,8,6,4] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step48629 : Forces 13 101 9 [2,3,0,0,0,1,0,7,0,8,6,4] [] Required := by
  refine splitGap ?_ step99214 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99215⟩, step99216⟩, step99217⟩, True.intro⟩, step99218⟩, True.intro⟩, step99219⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step21308 : Forces 13 101 8 [2,3,0,0,0,1,0,7,0,0,6,4] [] Required := by
  refine splitGap ?_ step48623 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48624⟩, step48625⟩, step48626⟩, True.intro⟩, step48627⟩, True.intro⟩, step48628⟩, step48629⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48630 : Forces 13 101 9 [2,3,0,0,0,1,0,0,7,0,6,4] [8] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step48631 : Forces 13 101 9 [2,3,8,0,0,1,0,0,7,0,6,4] [] Required := by
  refine priced 9999 [(370,p 0x32629265324e62278c41862083102),(741,p 0x32629255324e61e68841842082102),(370,p 0x2e52924cf1ce61a2108),(371,p 0x529444f1ce61a2108)] ?_
  decide +kernel

theorem step48632 : Forces 13 101 9 [2,3,0,8,0,1,0,0,7,0,6,4] [] Required := by
  refine priced 42 [(2,p 0x32629265528e622394834618830c2),(1,p 0x3262925d324e61e394824418820c2),(2,p 0x3262924d320e61e314824418820c2)] ?_
  decide +kernel

theorem step48633 : Forces 13 101 9 [2,3,0,0,8,1,0,0,7,0,6,4] [] Required := by
  refine priced 10001 [(547,p 0x32629265528e612728f34618830c2),(78,p 0x3262925d324e612728f34618830c2),(391,p 0x325a924d120e60e728d24318818c2),(78,p 0x325a924cf1ce60e72891c318818c2),(156,p 0x192d492678e73091c318818c2),(78,p 0x1729492278e73091c318818c2)] ?_
  decide +kernel

theorem step48634 : Forces 13 101 9 [2,3,0,0,0,1,8,0,7,0,6,4] [] Required := by
  refine priced 9999 [(245,p 0x32629264c41c620c5513c718838c2),(147,p 0x32629254941c4a0c44d24418820c2),(784,p 0x3262924c941c420c3cd24418820c2),(49,p 0x5ca52442103c91c318818c2),(197,p 0xa52842103491c318818c2)] ?_
  decide +kernel

theorem step48635 : Forces 13 101 9 [2,3,0,0,0,1,0,8,7,0,6,4] [] Required := by
  refine priced 9999 [(392,p 0x32629231482a51cc4cf34618830c2),(98,p 0x32629231482649cc44d34618830c2),(588,p 0x32629229482649cc3cd24418820c2),(164,p 0x1929491e39cc3491c318818c2),(33,p 0x294a1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step48636 : Forces 13 101 9 [2,3,0,0,0,1,0,0,7,8,6,4] [] Required := by
  refine priced 9997 [(45,p 0xcae59cc4d13c618830c2),(128,p 0xcae59cc45134618830c2),(45,p 0xcaa51cc44f34618830c2),(21,p 0xca241cc44f34418820c2),(12,p 0xca241cc44d24418820c2),(145,p 0xca241cc3cd24418820c2),(762,p 0xaa241cc3cd24418820c2),(21,p 0xaa241cc3cd24318818c2),(157,p 0xaa241cc3cd1c318818c2),(20,p 0x9a241cc3cd1c318818c2),(140,p 0x8a241cc3cd1c318818c2),(66,p 0x8a241cc3491c318818c2),(140,p 0x89e39cc3491c318818c2)] ?_
  decide +kernel

theorem step21309 : Forces 13 101 8 [2,3,0,0,0,1,0,0,7,0,6,4] [] Required := by
  refine splitGap ?_ step48630 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48631⟩, step48632⟩, step48633⟩, True.intro⟩, step48634⟩, step48635⟩, True.intro⟩, step48636⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48637 : Forces 13 101 9 [2,3,0,0,0,1,0,0,0,7,6,4] [8] Required := by
  refine priced 18 [(1,p 0x32ca649cc44f2c518828c2),(1,p 0x329a641cc3cd24418820c2),(1,p 0x269a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step48638 : Forces 13 101 9 [2,3,8,0,0,1,0,0,0,7,6,4] [] Required := by
  refine collision 0 3 9 11 13 ?_
  decide +kernel

theorem step48639 : Forces 13 101 9 [2,3,0,8,0,1,0,0,0,7,6,4] [] Required := by
  refine priced 10 [(1,p 0x1955120e61e314824418820c2),(1,p 0x174d120e61e314824318818c2)] ?_
  decide +kernel

theorem step48640 : Forces 13 101 9 [2,3,0,0,8,1,0,0,0,7,6,4] [] Required := by
  refine priced 10003 [(167,p 0x1965324e610728f34618830c2),(1083,p 0x1955120e60e728d24418818c2),(583,p 0x154d120e60e728d24318818c2),(84,p 0x9a278e73091c318818c2)] ?_
  decide +kernel

theorem step48641 : Forces 13 101 9 [2,3,0,0,0,1,8,0,0,7,6,4] [] Required := by
  refine priced 10001 [(152,p 0x1954941c4a0c44f24418820c2),(757,p 0x194c941c420c3cd24418820c2),(909,p 0x174c841c420c3cd24318818c2),(303,p 0x1544841c420c3491c318818c2),(455,p 0x84202108)] ?_
  decide +kernel

theorem step99220 : Forces 13 101 10 [2,3,0,0,0,1,0,8,0,7,6,4] [9] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step99221 : Forces 13 101 10 [2,3,9,0,0,1,0,8,0,7,6,4] [] Required := by
  refine priced 10001 [(294,p 0xc98941528e62278c41862083102),(882,p 0xb94941120e61e68841842082102),(295,p 0xb94941120e61a2108),(588,p 0x12948f1ce61a2108)] ?_
  decide +kernel

theorem step252484 : Forces 13 101 12 [2,3,0,9,0,1,0,8,0,7,6,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step252485 : Forces 13 101 12 [2,3,11,9,0,1,0,8,0,7,6,4] [] Required := by
  refine priced 9999 [(333,p 0x64c4a0992731118a40c51862883142),(667,p 0xa92941120e61a2948),(667,p 0x2a4a50447398314a),(1333,p 0x264a503c7398314a)] ?_
  decide +kernel

theorem step252486 : Forces 13 101 12 [2,3,0,9,11,1,0,8,0,7,6,4] [] Required := by
  refine priced 12 [(1,p 0x64c4a0a94730839441c834618830c2)] ?_
  decide +kernel

theorem step252487 : Forces 13 101 12 [2,3,0,9,0,1,11,8,0,7,6,4] [] Required := by
  refine priced 10002 [(455,p 0x64b4a04a4e252622394824418820c2),(909,p 0x1729281e314824418820c2),(454,p 0x1525281e314824318818c2)] ?_
  decide +kernel

theorem step252488 : Forces 13 101 12 [2,3,0,9,0,1,0,8,11,7,6,4] [] Required := by
  refine priced 9996 [(45,p 0x172ce62641483c618830c2),(128,p 0x172ce622414834618830c2),(45,p 0x1528e622394834618830c2),(21,p 0x1120e622394834418820c2),(12,p 0x1120e622314824418820c2),(907,p 0x1120e61e314824418820c2),(21,p 0x1120e61e314824318818c2),(317,p 0x1120e61e31481c318818c2),(66,p 0x448398314a1c318818c2),(140,p 0x3c7398314a1c318818c2)] ?_
  decide +kernel

theorem step165248 : Forces 13 101 11 [2,3,0,9,0,1,0,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step252484 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step252485⟩, True.intro⟩, step252486⟩, True.intro⟩, step252487⟩, True.intro⟩, step252488⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step99222 : Forces 13 101 10 [2,3,0,9,0,1,0,8,0,7,6,4] [] Required := by
  refine advance 10 12 ?_ step165248
  decide +kernel

theorem step99223 : Forces 13 101 10 [2,3,0,0,9,1,0,8,0,7,6,4] [] Required := by
  refine collision 4 6 10 12 10 ?_
  decide +kernel

theorem step99224 : Forces 13 101 10 [2,3,0,0,0,1,9,8,0,7,6,4] [] Required := by
  refine collision 5 7 10 12 10 ?_
  decide +kernel

theorem step99225 : Forces 13 101 10 [2,3,0,0,0,1,0,8,9,7,6,4] [] Required := by
  refine collision 7 9 9 12 17 ?_
  decide +kernel

theorem step48642 : Forces 13 101 9 [2,3,0,0,0,1,0,8,0,7,6,4] [] Required := by
  refine splitGap ?_ step99220 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step99221⟩, step99222⟩, step99223⟩, True.intro⟩, step99224⟩, True.intro⟩, step99225⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step48643 : Forces 13 101 9 [2,3,0,0,0,1,0,0,8,7,6,4] [] Required := by
  refine priced 10001 [(1429,p 0xaa241cc3cd24418818c2),(1428,p 0x44f1ce61a48e18c4)] ?_
  decide +kernel

theorem step21310 : Forces 13 101 8 [2,3,0,0,0,1,0,0,0,7,6,4] [] Required := by
  refine splitGap ?_ step48637 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step48638⟩, step48639⟩, step48640⟩, True.intro⟩, step48641⟩, step48642⟩, step48643⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step9859 : Forces 13 101 7 [2,3,0,0,0,1,0,0,0,0,6,4] [] Required := by
  refine splitGap ?_ step21303 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step21304⟩, step21305⟩, step21306⟩, True.intro⟩, step21307⟩, step21308⟩, step21309⟩, step21310⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step3884 : Forces 13 101 6 [2,3,0,0,0,1,0,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step9851 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step9852⟩, step9853⟩, step9854⟩, True.intro⟩, step9855⟩, step9856⟩, step9857⟩, step9858⟩, step9859⟩, True.intro⟩
  decide +kernel

theorem step1331 : Forces 13 101 5 [2,3,0,0,0,1,0,0,0,0,0,4] [] Required := by
  refine advance 0 2 ?_ step3884
  decide +kernel

theorem step336 : Forces 13 101 4 [2,3,0,0,0,1,0,0,0,0,0,0] [] Required := by
  refine splitGap ?_ step1322 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step1323⟩, step1324⟩, step1325⟩, True.intro⟩, step1326⟩, step1327⟩, step1328⟩, step1329⟩, step1330⟩, step1331⟩
  decide +kernel

theorem step337 : Forces 13 101 4 [2,0,3,0,0,1,0,0,0,0,0,0] [] Required := by
  refine priced 10002 [(244,p 0xcb2cb2ca649cc4cf1c831a3082),(488,p 0xcb2cb2ba649cc44d1883122082),(366,p 0xcb2caa9a241cc3c91083122082),(122,p 0xcb2caa9a241cc3c910830e1882),(487,p 0xcb2caa99e39cc34910830e1882),(732,p 0x325ad6)] ?_
  decide +kernel

theorem step338 : Forces 13 101 4 [2,0,0,3,0,1,0,0,0,0,0,0] [] Required := by
  refine priced 10003 [(256,p 0xcb2cb2caa49cc44829069a3082),(52,p 0xcb2cb2caa49cc4482906962082),(769,p 0xcb2cb2aa641cc3c72904922082),(154,p 0xcb2cb2aa241cc3462904922082),(154,p 0xcb2ca69a241cc3462904922082),(307,p 0x3262d621080a1082),(770,p 0x325ad6)] ?_
  decide +kernel

theorem step339 : Forces 13 101 4 [2,0,0,0,3,1,0,0,0,0,0,0] [] Required := by
  refine priced 10001 [(64,p 0xcb2cb2caa49cc24e52269a3082),(191,p 0xcb2cb2caa49cc24e51e69a3082),(95,p 0xcb2cb2caa49cc24e51e6962882),(64,p 0xcb2cb2ca649cc24e51e6962882),(191,p 0xcb2cb2ca649cc20e51a6962882),(32,p 0xcb2cb29a239cc1ce51a38e1882),(924,p 0xcb2caa9a239cc1ce51a38e1882),(31,p 0xcb2caa99e39cc1ce51a38e1882),(160,p 0x196554c842038e1882),(31,p 0xcb2529421080a1082)] ?_
  decide +kernel

theorem step340 : Forces 13 101 4 [2,0,0,0,0,1,3,0,0,0,0,0] [] Required := by
  refine priced 10002 [(247,p 0xcb2cb2c98838c4189a279e3882),(103,p 0xcb2cb2992838841879e4922082),(761,p 0xcb2cb2992838841879a4922082),(103,p 0xcb2caa990838841879a38e1882),(21,p 0xcb2caa990838841879238e1882),(61,p 0xcb2caa890838841879238e1882),(124,p 0xcb2ba6890838841879238e1882),(123,p 0x32c94a50842038a1082),(62,p 0xc98b58842038a1082),(123,p 0x19316b0a1082)] ?_
  decide +kernel

theorem step341 : Forces 13 101 4 [2,0,0,0,0,1,0,3,0,0,0,0] [] Required := by
  refine priced 10000 [(345,p 0xcb2cb2625054a3988a269a3082),(345,p 0xcb2cb262504c939889a6922082),(344,p 0xcb2cae525044839879a4922082),(345,p 0xcb2ca64a5044839869238e1882),(1035,p 0x64b5ac1084),(345,p 0x325ad6)] ?_
  decide +kernel

theorem step342 : Forces 13 101 4 [2,0,0,0,0,1,0,0,3,0,0,0] [] Required := by
  refine priced 10002 [(238,p 0xcb2c98a49954a39899e69a3082),(119,p 0xcb2c98a4994c939899e69a3082),(595,p 0xcb2c98a4954c939879a4922082),(238,p 0xcb2c98a4934c839879a4922082),(120,p 0xcb2c98a4933c739879a38e1882),(119,p 0xc98b58629438a1082),(238,p 0x64c5ac38a1082),(119,p 0x19316b0a1082)] ?_
  decide +kernel

theorem step343 : Forces 13 101 4 [2,0,0,0,0,1,0,0,0,3,0,0] [] Required := by
  refine priced 10 [(1,p 0xcb262d45d544839879a4922082),(1,p 0xcb262d45d544839879a48e1882)] ?_
  decide +kernel

theorem step1332 : Forces 13 101 5 [2,0,0,0,0,1,0,0,0,0,3,0] [4] Required := by
  refine priced 18 [(1,p 0xc98c5996594c939889e5962882),(1,p 0xc98c5996534c839879a4922082),(1,p 0xc98c5994d344739869638e1882),(6,p 0x6318)] ?_
  decide +kernel

end Pure13L101
