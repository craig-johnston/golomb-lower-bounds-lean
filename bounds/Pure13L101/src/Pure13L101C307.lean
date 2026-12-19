import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step563 : Forces 13 101 5 [1,0,0,3,0,2,0,0,0,0,0,0] [4] Required := by
  refine priced 18 [(1,p 0xcb2cb2ca649cc4472905962882),(1,p 0xcb2cb29a641cc3c62904922082),(1,p 0xcb2ca69a239cc34529038e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step564 : Forces 13 101 5 [1,4,0,3,0,2,0,0,0,0,0,0] [] Required := by
  refine priced 10003 [(256,p 0x65965965524e622414834618830c2),(52,p 0x65965965524e622414834518820c2),(769,p 0x65965955320e61e394824418820c2),(154,p 0x65965955120e61a314824418820c2),(154,p 0x6596534d120e61a314824418820c2),(307,p 0x64c5ac4210),(770,p 0x325ad6)] ?_
  decide +kernel

theorem step565 : Forces 13 101 5 [1,0,4,3,0,2,0,0,0,0,0,0] [] Required := by
  refine priced 10003 [(256,p 0x65965965524e622414818a31a3082),(52,p 0x65965965524e622414818a3162082),(769,p 0x32cb2caa990730f1ca4122082),(154,p 0x32cb2caa890730d18a4122082),(154,p 0x32cb29a6890730d18a4122082),(307,p 0x3262d621080a1082),(770,p 0x325ad6)] ?_
  decide +kernel

theorem step566 : Forces 13 101 5 [1,0,0,3,4,2,0,0,0,0,0,0] [] Required := by
  refine priced 10003 [(256,p 0x65965965524e610728839069a3082),(52,p 0x65965965524e61072883906962082),(769,p 0x65965955320e60e72873904922082),(154,p 0x196596554483984922082),(154,p 0x196594d34483984922082),(307,p 0x3262d621080a1082),(770,p 0x325ad6)] ?_
  decide +kernel

theorem step567 : Forces 13 101 5 [1,0,0,3,0,2,4,0,0,0,0,0] [] Required := by
  refine priced 10002 [(376,p 0x65965964b41c4a0c4482906962882),(93,p 0x65965964b41c4a0c4482905962882),(329,p 0x6596594c941c420c3c72905922082),(376,p 0x6596594c941c420c3c62904922082),(141,p 0x32cb29a2420e2c52904922082),(93,p 0xcb25a9421080a1082),(282,p 0x192d6b0a1082),(423,p 0x64b5ac1084)] ?_
  decide +kernel

theorem step568 : Forces 13 101 5 [1,0,0,3,0,2,0,4,0,0,0,0] [] Required := by
  refine priced 10000 [(345,p 0x65965931282a51cc44829069a3082),(345,p 0x65965931282649cc4462906922082),(344,p 0x65965729282241cc3c62904922082),(345,p 0x196594c94a0890730629438e1882),(1035,p 0x64b5ac1084),(345,p 0x325ad6)] ?_
  decide +kernel

theorem step569 : Forces 13 101 5 [1,0,0,3,0,2,0,0,4,0,0,0] [] Required := by
  refine priced 10002 [(238,p 0x65964c524caa51cc4c729069a3082),(119,p 0x65964c524ca649cc4c729069a3082),(595,p 0x65964c524aa649cc3c62904922082),(238,p 0x65964c5249a641cc3c62904922082),(120,p 0x65964c52499e39cc3c629038e1882),(119,p 0xc98b58629438a1082),(238,p 0x64c5ac38a1082),(119,p 0x19316b0a1082)] ?_
  decide +kernel

theorem step570 : Forces 13 101 5 [1,0,0,3,0,2,0,0,0,4,0,0] [] Required := by
  refine priced 10003 [(256,p 0x659316a32caa49cc44829069a3082),(52,p 0x659316a32caa49cc4482906962082),(769,p 0x659316a32aa641cc3c72904922082),(154,p 0x659316a32aa241cc3462904922082),(154,p 0x659316a269a241cc3462904922082),(307,p 0x3262d621080a1082),(770,p 0x325ad6)] ?_
  decide +kernel

theorem step571 : Forces 13 101 5 [1,0,0,3,0,2,0,0,0,0,4,0] [] Required := by
  refine priced 10001 [(381,p 0x64c62ccb2cae51cc44829069a3082),(286,p 0x64c62ccb2ba649cc3c72905922082),(190,p 0x64c62ccb29a241cc3c72904922082),(381,p 0x64c62ccae9a241cc3462904922082),(95,p 0x19318b14a5111ce70a1082),(429,p 0x318c0a1082)] ?_
  decide +kernel

theorem step1887 : Forces 13 101 6 [1,0,0,3,0,2,0,0,0,0,0,4] [5] Required := by
  refine priced 18 [(1,p 0x32cb2ca649cc4472905962882),(1,p 0x32cb29a641cc3c62904922082),(1,p 0x32ca69a239cc34529038e1882)] ?_
  decide +kernel

theorem step1888 : Forces 13 101 6 [1,5,0,3,0,2,0,0,0,0,0,4] [] Required := by
  refine priced 10004 [(455,p 0x1965965528e622414834618830c2),(303,p 0x1965955324e61e394824418820c2),(151,p 0x1965955120e61a314824418820c2),(303,p 0x196574d120e61a314824418820c2),(303,p 0x5ca52839ce),(1818,p 0x5ad6)] ?_
  decide +kernel

theorem step1889 : Forces 13 101 6 [1,0,5,3,0,2,0,0,0,0,0,4] [] Required := by
  refine priced 10001 [(179,p 0x1965965524e62241481ca3162882),(90,p 0x1965955320e61e39481ca3162882),(18,p 0x1965955320e61e314818a3122082),(788,p 0x1965955320e61a314818a3122082),(90,p 0x196594d320e61a314818a3122082),(18,p 0x196554d320e61a314818a3122082),(376,p 0x196534d320e616294814a3122082),(18,p 0x1965345120e616294814a3122082),(143,p 0x64a52839ce),(359,p 0xc5ac39ce)] ?_
  decide +kernel

theorem step1890 : Forces 13 101 6 [1,0,0,3,5,2,0,0,0,0,0,4] [] Required := by
  refine priced 9999 [(329,p 0x1965965520e61072883906962882),(66,p 0x1965965320e61072883905962882),(263,p 0x1965965320e61072873905962882),(66,p 0x1965955320e61072873905962882),(197,p 0x1965955320e60e72873905962882),(197,p 0x196594d320e60e72873905922082),(724,p 0x6554d11ce70a1082)] ?_
  decide +kernel

theorem step1891 : Forces 13 101 6 [1,0,0,3,0,2,5,0,0,0,0,4] [] Required := by
  refine priced 10001 [(143,p 0x1965964c41c620c44829079a3082),(500,p 0x1965954941c4a0c3c72904922082),(143,p 0x196594c941c420c3c72904922082),(285,p 0x196574c941c420c3c72904922082),(143,p 0x196574c841c420c3c72904922082),(286,p 0x196554c841c420c3c62904922082),(214,p 0x32529421080a1082)] ?_
  decide +kernel

theorem step1892 : Forces 13 101 6 [1,0,0,3,0,2,0,5,0,0,0,4] [] Required := by
  refine priced 10000 [(287,p 0x1965931282a51cc44829069a3082),(17,p 0x1965931282a49cc44829069a3082),(287,p 0x1965931282a49cc4482906922082),(169,p 0x1965931282649cc3c62904922082),(507,p 0x1965525282241cc3462904922082),(253,p 0x17294a0a1082),(338,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step1893 : Forces 13 101 6 [1,0,0,3,0,2,0,0,5,0,0,4] [] Required := by
  refine priced 10000 [(303,p 0x1964c524caa49cc3c72906962882),(152,p 0x1964c524ca649cc3c72905962882),(151,p 0x1964c524ba649cc3c72905962882),(152,p 0x1964c524ba649cc3c72905922082),(454,p 0x1964c524aa649cc3c72905922082),(758,p 0x2d6b0a1082)] ?_
  decide +kernel

theorem step1894 : Forces 13 101 6 [1,0,0,3,0,2,0,0,0,5,0,4] [] Required := by
  refine priced 10002 [(152,p 0x19316a32cb259cc44829079a3082),(151,p 0x19316a32cae51cc44829069a3082),(253,p 0x19316a32ba241cc3c72904922082),(353,p 0x19316a32aa241cc3c72904922082),(253,p 0x19316a32aa241cc3c62904922082),(176,p 0x19316a2a8a241cc3462904922082),(379,p 0x5ad621080a1082)] ?_
  decide +kernel

theorem step5132 : Forces 13 101 7 [1,0,0,3,0,2,0,0,0,0,5,4] [6] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc4472905962882),(1,p 0xcb29a641cc3c62904922082),(1,p 0xca69a239cc34529038e1882)] ?_
  decide +kernel

theorem step26298 : Forces 13 101 9 [1,6,0,3,0,2,0,0,0,0,5,4] [8] Required := by
  refine priced 18 [(1,p 0x65965324e62239482c518828c2),(1,p 0x6594d320e61e314824418820c2),(1,p 0x6534d11ce61a29481c318818c2)] ?_
  decide +kernel

theorem step26299 : Forces 13 101 9 [1,6,8,3,0,2,0,0,0,0,5,4] [] Required := by
  refine priced 3 [(1,p 0x6534d11ce61a2948)] ?_
  decide +kernel

theorem step26300 : Forces 13 101 9 [1,6,0,3,8,2,0,0,0,0,5,4] [] Required := by
  refine priced 9998 [(476,p 0x32cb2992730839441c834618830c2),(476,p 0x32cae992730839439c82c518828c2),(477,p 0xba689e39cc)] ?_
  decide +kernel

theorem step26301 : Forces 13 101 9 [1,6,0,3,0,2,8,0,0,0,5,4] [] Required := by
  refine priced 10002 [(833,p 0x32caa4a0e250622394824418820c2),(834,p 0x32ba6420e21061e314824418820c2)] ?_
  decide +kernel

theorem step109781 : Forces 13 101 11 [1,6,0,3,0,2,0,8,0,0,5,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step109782 : Forces 13 101 11 [1,6,10,3,0,2,0,8,0,0,5,4] [] Required := by
  refine priced 10004 [(313,p 0x6592d282641cc3462902946),(937,p 0x65525282641cc3462902946),(938,p 0x32a92941120e61a3148)] ?_
  decide +kernel

theorem step109783 : Forces 13 101 11 [1,6,0,3,10,2,0,8,0,0,5,4] [] Required := by
  refine priced 10 [(1,p 0x1964c4a0990730839441c834518828c2),(1,p 0x5494a439ce)] ?_
  decide +kernel

theorem step176607 : Forces 13 101 12 [1,6,0,3,0,2,10,8,0,0,5,4] [11] Required := by
  refine priced 18 [(1,p 0x1964c4a04a4e25262239482c518828c2),(1,p 0xcb24a5025271e314824418820c2),(1,p 0x65325281a29481c318818c2)] ?_
  decide +kernel

theorem step176608 : Forces 13 101 12 [1,6,11,3,0,2,10,8,0,0,5,4] [] Required := by
  refine collision 0 3 6 8 18 ?_
  decide +kernel

theorem step176609 : Forces 13 101 12 [1,6,0,3,11,2,10,8,0,0,5,4] [] Required := by
  refine priced 18 [(1,p 0x32c98940949c4a4c2c518828c2),(1,p 0x196494a04a4e24418820c2),(1,p 0xca64a501c318818c2)] ?_
  decide +kernel

theorem step176610 : Forces 13 101 12 [1,6,0,3,0,2,10,8,11,0,5,4] [] Required := by
  refine priced 7 [(1,p 0x32629229481e39482c418820c2)] ?_
  decide +kernel

theorem step176611 : Forces 13 101 12 [1,6,0,3,0,2,10,8,0,11,5,4] [] Required := by
  refine collision 5 8 9 12 20 ?_
  decide +kernel

theorem step109784 : Forces 13 101 11 [1,6,0,3,0,2,10,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step176607 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176608⟩, True.intro⟩, step176609⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176610⟩, step176611⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109785 : Forces 13 101 11 [1,6,0,3,0,2,0,8,10,0,5,4] [] Required := by
  refine priced 8 [(1,p 0x19314916a41324e61e394834418820c2)] ?_
  decide +kernel

theorem step176612 : Forces 13 101 12 [1,6,0,3,0,2,0,8,0,10,5,4] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step176613 : Forces 13 101 12 [1,6,11,3,0,2,0,8,0,10,5,4] [] Required := by
  refine priced 11 [(1,p 0x192d282241cc3462902946),(2,p 0x99294111ce61a2948)] ?_
  decide +kernel

theorem step176614 : Forces 13 101 12 [1,6,0,3,11,2,0,8,0,10,5,4] [] Required := by
  refine priced 9998 [(769,p 0x64c4a0992730839441c834618830c2),(769,p 0x12948739c18c6),(1539,p 0x94a439ce)] ?_
  decide +kernel

theorem step176615 : Forces 13 101 12 [1,6,0,3,0,2,11,8,0,10,5,4] [] Required := by
  refine collision 6 8 9 12 19 ?_
  decide +kernel

theorem step176616 : Forces 13 101 12 [1,6,0,3,0,2,0,8,11,10,5,4] [] Required := by
  refine collision 7 9 9 12 19 ?_
  decide +kernel

theorem step109786 : Forces 13 101 11 [1,6,0,3,0,2,0,8,0,10,5,4] [] Required := by
  refine splitGap ?_ step176612 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176613⟩, True.intro⟩, step176614⟩, True.intro⟩, step176615⟩, True.intro⟩, step176616⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57619 : Forces 13 101 10 [1,6,0,3,0,2,0,8,0,0,5,4] [] Required := by
  refine splitGap ?_ step109781 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109782⟩, True.intro⟩, step109783⟩, True.intro⟩, step109784⟩, True.intro⟩, step109785⟩, step109786⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26302 : Forces 13 101 9 [1,6,0,3,0,2,0,8,0,0,5,4] [] Required := by
  refine advance 10 12 ?_ step57619
  decide +kernel

theorem step26303 : Forces 13 101 9 [1,6,0,3,0,2,0,0,8,0,5,4] [] Required := by
  refine priced 10002 [(208,p 0x32629265528e622394834618830c2),(209,p 0x32629265324e622394834618830c2),(416,p 0x32629255324e61e394824418820c2),(417,p 0x32629255320e61e314824418820c2)] ?_
  decide +kernel

theorem step26304 : Forces 13 101 9 [1,6,0,3,0,2,0,0,0,8,5,4] [] Required := by
  refine priced 10002 [(1667,p 0x1955120e61e394824418820c2),(1666,p 0x4210)] ?_
  decide +kernel

theorem step11957 : Forces 13 101 8 [1,6,0,3,0,2,0,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step26298 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26299⟩, True.intro⟩, step26300⟩, True.intro⟩, step26301⟩, step26302⟩, step26303⟩, step26304⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5133 : Forces 13 101 7 [1,6,0,3,0,2,0,0,0,0,5,4] [] Required := by
  refine advance 0 2 ?_ step11957
  decide +kernel

theorem step5134 : Forces 13 101 7 [1,0,6,3,0,2,0,0,0,0,5,4] [] Required := by
  refine collision 2 4 10 12 9 ?_
  decide +kernel

theorem step5135 : Forces 13 101 7 [1,0,0,3,6,2,0,0,0,0,5,4] [] Required := by
  refine collision 3 5 10 12 9 ?_
  decide +kernel

theorem step5136 : Forces 13 101 7 [1,0,0,3,0,2,6,0,0,0,5,4] [] Required := by
  refine priced 10000 [(79,p 0x65964c41c5a0c44829079a3082),(715,p 0x65954941c4a0c3c72905922082),(476,p 0x6574c941c420c3c72904922082),(159,p 0x6574c841c420c3c72904922082),(79,p 0xca6890838841848a1082),(476,p 0x529421080a1082)] ?_
  decide +kernel

theorem step5137 : Forces 13 101 7 [1,0,0,3,0,2,0,6,0,0,5,4] [] Required := by
  refine priced 40 [(1,p 0x65931282e59cc44829069a3082),(2,p 0x65931282649cc4472906922082),(2,p 0x65525282241cc3462904922082),(1,p 0x294a0a1082)] ?_
  decide +kernel

theorem step5138 : Forces 13 101 7 [1,0,0,3,0,2,0,0,6,0,5,4] [] Required := by
  refine priced 8 [(1,p 0x64c524ba649cc3c72906922082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step5139 : Forces 13 101 7 [1,0,0,3,0,2,0,0,0,6,5,4] [] Required := by
  refine priced 10002 [(278,p 0x32caa49cc4482906962882),(278,p 0x32ca641cc3c72906922082),(555,p 0x32aa241cc3c72904922082),(278,p 0x2e9a241cc3462904922082),(555,p 0x111ce70a1082)] ?_
  decide +kernel

theorem step1895 : Forces 13 101 6 [1,0,0,3,0,2,0,0,0,0,5,4] [] Required := by
  refine splitGap ?_ step5132 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5133⟩, step5134⟩, True.intro⟩, step5135⟩, True.intro⟩, step5136⟩, step5137⟩, step5138⟩, step5139⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step572 : Forces 13 101 5 [1,0,0,3,0,2,0,0,0,0,0,4] [] Required := by
  refine splitGap ?_ step1887 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1888⟩, step1889⟩, True.intro⟩, step1890⟩, True.intro⟩, step1891⟩, step1892⟩, step1893⟩, step1894⟩, step1895⟩, True.intro⟩
  decide +kernel

theorem step117 : Forces 13 101 4 [1,0,0,3,0,2,0,0,0,0,0,0] [] Required := by
  refine splitGap ?_ step563 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step564⟩, step565⟩, True.intro⟩, step566⟩, True.intro⟩, step567⟩, step568⟩, step569⟩, step570⟩, step571⟩, step572⟩
  decide +kernel

theorem step118 : Forces 13 101 4 [1,0,0,0,3,2,0,0,0,0,0,0] [] Required := by
  refine priced 10001 [(64,p 0xcb2cb2caa49cc24e52269a3082),(191,p 0xcb2cb2caa49cc24e51e69a3082),(95,p 0xcb2cb2caa49cc24e51e6962882),(64,p 0xcb2cb2ca649cc24e51e6962882),(191,p 0xcb2cb2ca649cc20e51a6962882),(32,p 0xcb2cb29a239cc1ce51a38e1882),(924,p 0xcb2caa9a239cc1ce51a38e1882),(31,p 0xcb2caa99e39cc1ce51a38e1882),(160,p 0x196554c842038e1882),(31,p 0xcb2529421080a1082)] ?_
  decide +kernel

theorem step119 : Forces 13 101 4 [1,0,0,0,0,2,3,0,0,0,0,0] [] Required := by
  refine priced 10002 [(247,p 0xcb2cb2c98838c4189a279e3882),(103,p 0xcb2cb2992838841879e4922082),(761,p 0xcb2cb2992838841879a4922082),(103,p 0xcb2caa990838841879a38e1882),(21,p 0xcb2caa990838841879238e1882),(61,p 0xcb2caa890838841879238e1882),(124,p 0xcb2ba6890838841879238e1882),(123,p 0x32c94a50842038a1082),(62,p 0xc98b58842038a1082),(123,p 0x19316b0a1082)] ?_
  decide +kernel

theorem step573 : Forces 13 101 5 [1,0,0,0,0,2,0,3,0,0,0,0] [4] Required := by
  refine priced 18 [(1,p 0xcb2cb262504c939889e5962882),(1,p 0xcb2cb24a504c839879a4922082),(1,p 0xcb2ca64a5044739869638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step574 : Forces 13 101 5 [1,4,0,0,0,2,0,3,0,0,0,0] [] Required := by
  refine priced 10000 [(345,p 0x65965931282a51cc45134618830c2),(345,p 0x65965931282649cc44d34418820c2),(344,p 0x65965729282241cc3cd24418820c2),(345,p 0x65965325282241cc3491c318818c2),(1380,p 0x325ad6)] ?_
  decide +kernel

theorem step575 : Forces 13 101 5 [1,0,4,0,0,2,0,3,0,0,0,0] [] Required := by
  refine priced 10000 [(345,p 0x65965931282a51cc45118831a3082),(345,p 0x65965931282649cc44d1883122082),(344,p 0x65965729282241cc3cd1083122082),(345,p 0x196594c94a0890730d10840e1882),(1035,p 0x64b5ac1084),(345,p 0x325ad6)] ?_
  decide +kernel

theorem step576 : Forces 13 101 5 [1,0,0,4,0,2,0,3,0,0,0,0] [] Required := by
  refine priced 10000 [(345,p 0x65965931282a51cc44829069a3082),(345,p 0x65965931282649cc4462906922082),(344,p 0x65965729282241cc3c62904922082),(345,p 0x196594c94a0890730629438e1882),(1035,p 0x64b5ac1084),(345,p 0x325ad6)] ?_
  decide +kernel

theorem step577 : Forces 13 101 5 [1,0,0,0,4,2,0,3,0,0,0,0] [] Required := by
  refine priced 10000 [(345,p 0x65965931282a51cc20e52269a3082),(345,p 0x65965931282649cc20e51a6922082),(344,p 0x65965729282241cc1ce51a4922082),(345,p 0x32cb2992941120e61238e1882),(1035,p 0x64b5ac1084),(345,p 0x325ad6)] ?_
  decide +kernel

theorem step578 : Forces 13 101 5 [1,0,0,0,0,2,4,3,0,0,0,0] [] Required := by
  refine priced 10000 [(345,p 0x659659312814938a4988a269a3082),(345,p 0x659659312812938949889a6922082),(344,p 0x196595ca4a079a4922082),(345,p 0x196594c94a069238e1882),(1035,p 0x64b5ac1084),(345,p 0x325ad6)] ?_
  decide +kernel

theorem step579 : Forces 13 101 5 [1,0,0,0,0,2,0,3,4,0,0,0] [] Required := by
  refine priced 10002 [(238,p 0x65964c524629054a39899e69a3082),(119,p 0x65964c52462904c939899e69a3082),(595,p 0x65964c52452904c939879a4922082),(238,p 0x32cb262924c839879a4922082),(120,p 0x32cb262923c739879a38e1882),(119,p 0xc98b58629438a1082),(238,p 0x64c5ac38a1082),(119,p 0x19316b0a1082)] ?_
  decide +kernel

theorem step580 : Forces 13 101 5 [1,0,0,0,0,2,0,3,0,4,0,0] [] Required := by
  refine priced 10000 [(345,p 0x659316a32625054a3988a269a3082),(345,p 0x659316a3262504c939889a6922082),(344,p 0x659316a2e525044839879a4922082),(345,p 0x659316a264a5044839869238e1882),(1035,p 0x64b5ac1084),(345,p 0x325ad6)] ?_
  decide +kernel

theorem step1896 : Forces 13 101 6 [1,0,0,0,0,2,0,3,0,0,4,0] [5] Required := by
  refine priced 18 [(1,p 0x64c62ccb262504c939889e5962882),(1,p 0x64c62ccb24a504c839879a4922082),(1,p 0x64c62cca64a5044739869638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step1897 : Forces 13 101 6 [1,5,0,0,0,2,0,3,0,0,4,0] [] Required := by
  refine priced 10000 [(167,p 0x32631665931282e51cc4d134618830c2),(333,p 0x32631665931282a51cc44f34618830c2),(167,p 0x32631665729282641cc3cd24418820c2),(333,p 0x32631665729282241cc3cd24418820c2),(333,p 0x32631665525282241cc3491c318818c2),(2000,p 0x6318)] ?_
  decide +kernel

theorem step1898 : Forces 13 101 6 [1,0,5,0,0,2,0,3,0,0,4,0] [] Required := by
  refine priced 10000 [(597,p 0x32631665931282a49cc44d1883162882),(149,p 0x32631665931282649cc44d1883162882),(75,p 0x32631665325282641cc3cb1483122082),(373,p 0x32631665325282241cc34b10830e1882),(75,p 0x32631665325282239cc34b10830e1882),(373,p 0x32631665325282239cc34910830e1882),(74,p 0xc98c5894a441ce14a50e1882)] ?_
  decide +kernel

theorem step1899 : Forces 13 101 6 [1,0,0,5,0,2,0,3,0,0,4,0] [] Required := by
  refine priced 10001 [(381,p 0x32631665931282e51cc44829069a3082),(286,p 0x3263166592d282649cc3c72905922082),(190,p 0x32631665925282241cc3c72904922082),(381,p 0x32631665725282241cc3462904922082),(95,p 0x64c62c52941ce70a1082),(429,p 0x318c0a1082)] ?_
  decide +kernel

theorem step1900 : Forces 13 101 6 [1,0,0,0,5,2,0,3,0,0,4,0] [] Required := by
  refine priced 10002 [(586,p 0x32631665931282649cc24e51e69a3082),(34,p 0x3263166592d282241cc20e51a48e1882),(368,p 0x32631665725282241cc20e51a38e1882),(226,p 0x32631665725282239cc1ce51638e1882),(118,p 0x32631665725281e39cc1ce51638e1882),(226,p 0x19318b32992940f1ce61638e1882),(17,p 0x64c62cb92948739c38a1082),(92,p 0x3263162d4a0a1082),(16,p 0x19318b0a1082)] ?_
  decide +kernel

theorem step1901 : Forces 13 101 6 [1,0,0,0,0,2,5,3,0,0,4,0] [] Required := by
  refine priced 10001 [(481,p 0x32631665931281893894988a27962882),(96,p 0x32631665931281893894988a25962882),(769,p 0x19318b32992940949c69648e1882),(192,p 0x3263165c94a459238e1882),(193,p 0xc98c58b52859238a1082),(577,p 0x19318b0a1082)] ?_
  decide +kernel

theorem step1902 : Forces 13 101 6 [1,0,0,0,0,2,0,3,5,0,4,0] [] Required := by
  refine priced 10001 [(217,p 0x32631664c524629054a39899e79a3082),(218,p 0x32631664c524629054939899e69a3082),(435,p 0x32631664c52452904c939879a4922082),(217,p 0x19318b3262924c839879a4922082),(217,p 0x19318b325a923c739869238e1882),(435,p 0x318c0a1082)] ?_
  decide +kernel

theorem step1903 : Forces 13 101 6 [1,0,0,0,0,2,0,3,0,5,4,0] [] Required := by
  refine priced 9997 [(45,p 0x326316318a3262505cb3989a279a3082),(128,p 0x326316318a3262505cb3988a269a3082),(45,p 0x326316318a32625054a39889e69a3082),(21,p 0x326316318a32625044839889e6922082),(12,p 0x326316318a32625044839889a4922082),(145,p 0x326316318a32625044839879a4922082),(160,p 0x326316318a32525044839879a4922082),(602,p 0x326316318a2e525044839879a4922082),(21,p 0x326316318a2e525044839879a48e1882),(157,p 0x326316318a2e525044839879a38e1882),(20,p 0x326316318a2e4a5044839879a38e1882),(140,p 0xc98c58c6285a5244839879a38e1882),(66,p 0xc98c58c6284a5244839869238e1882),(140,p 0xc98c58c6284a523c739869238e1882),(3298,p 0x6318)] ?_
  decide +kernel

theorem step5140 : Forces 13 101 7 [1,0,0,0,0,2,0,3,0,0,4,5] [6] Required := by
  refine priced 18 [(1,p 0xcb262504c939889e5962882),(1,p 0xcb24a504c839879a4922082),(1,p 0xca64a5044739869638e1882)] ?_
  decide +kernel

theorem step26305 : Forces 13 101 9 [1,6,0,0,0,2,0,3,0,0,4,5] [8] Required := by
  refine priced 18 [(1,p 0x65931282649cc44f2c518828c2),(1,p 0x65925282641cc3cd24418820c2),(1,p 0x65325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26306 : Forces 13 101 9 [1,6,8,0,0,2,0,3,0,0,4,5] [] Required := by
  refine priced 40 [(2,p 0x32c98941324e62268c41862083102),(1,p 0x32c96941324e62268c41842082102),(3,p 0xcaa4a504483986922106),(1,p 0xba64a504483986922106)] ?_
  decide +kernel

theorem step109787 : Forces 13 101 11 [1,6,0,8,0,2,0,3,0,0,4,5] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62239482c518828c2),(1,p 0x32c92941320e61e314824418820c2),(1,p 0x3299294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step109788 : Forces 13 101 11 [1,6,10,8,0,2,0,3,0,0,4,5] [] Required := by
  refine priced 10001 [(278,p 0x1964c4a0a94731120a40c51862883142),(463,p 0x65931282649cc4462903146),(185,p 0x32b94941120e61a3148),(555,p 0x32992941120e61a2948)] ?_
  decide +kernel

theorem step109789 : Forces 13 101 11 [1,6,0,8,10,2,0,3,0,0,4,5] [] Required := by
  refine priced 10000 [(333,p 0x1964c4a0992730839441c834618830c2),(667,p 0x1964c4a0992730839439c82c518828c2)] ?_
  decide +kernel

theorem step109790 : Forces 13 101 11 [1,6,0,8,0,2,10,3,0,0,4,5] [] Required := by
  refine priced 9998 [(83,p 0x1964c4a0624e312626494844818840c2),(306,p 0x1964c4a0624e312626414834618830c2),(83,p 0x1964c4a05a4e2d2626414834618830c2),(278,p 0x65325281a294824318818c2),(472,p 0x194c94a0314a24318818c2),(278,p 0x194c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step109791 : Forces 13 101 11 [1,6,0,8,0,2,0,3,10,0,4,5] [] Required := by
  refine priced 33 [(2,p 0x19314918a41524e622414834518828c2),(1,p 0x19314916a41324e61a31482c418820c2),(1,p 0xc96a49320e61a314824418820c2)] ?_
  decide +kernel

theorem step176617 : Forces 13 101 12 [1,6,0,8,0,2,0,3,0,10,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step176618 : Forces 13 101 12 [1,6,11,8,0,2,0,3,0,10,4,5] [] Required := by
  refine collision 2 4 9 12 19 ?_
  decide +kernel

theorem step176619 : Forces 13 101 12 [1,6,0,8,11,2,0,3,0,10,4,5] [] Required := by
  refine collision 3 5 9 12 19 ?_
  decide +kernel

theorem step176620 : Forces 13 101 12 [1,6,0,8,0,2,11,3,0,10,4,5] [] Required := by
  refine collision 6 8 9 11 14 ?_
  decide +kernel

theorem step176621 : Forces 13 101 12 [1,6,0,8,0,2,0,3,11,10,4,5] [] Required := by
  refine collision 7 9 9 11 14 ?_
  decide +kernel

theorem step109792 : Forces 13 101 11 [1,6,0,8,0,2,0,3,0,10,4,5] [] Required := by
  refine splitGap ?_ step176617 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176618⟩, True.intro⟩, step176619⟩, True.intro⟩, step176620⟩, True.intro⟩, step176621⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57620 : Forces 13 101 10 [1,6,0,8,0,2,0,3,0,0,4,5] [] Required := by
  refine splitGap ?_ step109787 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109788⟩, True.intro⟩, step109789⟩, True.intro⟩, step109790⟩, True.intro⟩, step109791⟩, step109792⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26307 : Forces 13 101 9 [1,6,0,8,0,2,0,3,0,0,4,5] [] Required := by
  refine advance 10 12 ?_ step57620
  decide +kernel

theorem step26308 : Forces 13 101 9 [1,6,0,0,8,2,0,3,0,0,4,5] [] Required := by
  refine priced 9998 [(545,p 0x32c98941724e612729134618830c2),(182,p 0x32c98941524e612728d34518828c2),(182,p 0x32a94941120e610728d1c318818c2),(1091,p 0xa52818c6),(182,p 0x5294)] ?_
  decide +kernel

theorem step26309 : Forces 13 101 9 [1,6,0,0,0,2,8,3,0,0,4,5] [] Required := by
  refine priced 9 [(1,p 0x32b94940949c4a4c44f24418820c2),(1,p 0xba64a503491c318818c2)] ?_
  decide +kernel

theorem step26310 : Forces 13 101 9 [1,6,0,0,0,2,0,3,8,0,4,5] [] Required := by
  refine priced 9999 [(392,p 0x32629231482a51cc4cf34618830c2),(98,p 0x32629231482649cc44d34618830c2),(539,p 0x3262922d482649cc3cd24418820c2),(49,p 0x325a9229482649cc3cd24418820c2),(197,p 0x294a1e39cc3491c318818c2)] ?_
  decide +kernel

theorem step109793 : Forces 13 101 11 [1,6,0,0,0,2,0,3,0,8,4,5] [10] Required := by
  refine priced 18 [(1,p 0x1931282649cc44f2c518828c2),(1,p 0x1925282641cc3cd24418820c2),(1,p 0x1325282239cc34b1c318818c2)] ?_
  decide +kernel

theorem step109794 : Forces 13 101 11 [1,6,10,0,0,2,0,3,0,8,4,5] [] Required := by
  refine collision 0 3 9 12 17 ?_
  decide +kernel

theorem step176622 : Forces 13 101 12 [1,6,0,10,0,2,0,3,0,8,4,5] [11] Required := by
  refine priced 18 [(1,p 0xc98941324e62239482c518828c2),(1,p 0xc92941320e61e314824418820c2),(1,p 0x99294111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step176623 : Forces 13 101 12 [1,6,11,10,0,2,0,3,0,8,4,5] [] Required := by
  refine collision 1 3 9 12 17 ?_
  decide +kernel

theorem step176624 : Forces 13 101 12 [1,6,0,10,11,2,0,3,0,8,4,5] [] Required := by
  refine priced 10000 [(455,p 0x64c4a0a92730839441c834618830c2),(454,p 0x64c4a0a92730839441c834518828c2)] ?_
  decide +kernel

theorem step176625 : Forces 13 101 12 [1,6,0,10,0,2,11,3,0,8,4,5] [] Required := by
  refine priced 9999 [(256,p 0x64c4a05a4e2d2622394824418820c2),(257,p 0x1729281a29481c318818c2),(2308,p 0x1325281a29481c318818c2),(256,p 0x4c94a0314a1c318818c2)] ?_
  decide +kernel

theorem step176626 : Forces 13 101 12 [1,6,0,10,0,2,0,3,11,8,4,5] [] Required := by
  refine priced 18 [(1,p 0x1324e62239482c518828c2),(1,p 0x1320e61e314824418820c2),(1,p 0x111ce61a29481c318818c2)] ?_
  decide +kernel

theorem step109795 : Forces 13 101 11 [1,6,0,10,0,2,0,3,0,8,4,5] [] Required := by
  refine splitGap ?_ step176622 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step176623⟩, True.intro⟩, step176624⟩, True.intro⟩, step176625⟩, True.intro⟩, step176626⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109796 : Forces 13 101 11 [1,6,0,0,10,2,0,3,0,8,4,5] [] Required := by
  refine collision 4 6 9 11 12 ?_
  decide +kernel

theorem step109797 : Forces 13 101 11 [1,6,0,0,0,2,10,3,0,8,4,5] [] Required := by
  refine collision 5 7 9 11 12 ?_
  decide +kernel

theorem step109798 : Forces 13 101 11 [1,6,0,0,0,2,0,3,10,8,4,5] [] Required := by
  refine priced 18 [(1,p 0x2649cc44f2c518828c2),(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2)] ?_
  decide +kernel

theorem step57621 : Forces 13 101 10 [1,6,0,0,0,2,0,3,0,8,4,5] [] Required := by
  refine splitGap ?_ step109793 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109794⟩, step109795⟩, step109796⟩, True.intro⟩, step109797⟩, True.intro⟩, step109798⟩, True.intro⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step26311 : Forces 13 101 9 [1,6,0,0,0,2,0,3,0,8,4,5] [] Required := by
  refine advance 10 12 ?_ step57621
  decide +kernel

theorem step11958 : Forces 13 101 8 [1,6,0,0,0,2,0,3,0,0,4,5] [] Required := by
  refine splitGap ?_ step26305 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step26306⟩, step26307⟩, step26308⟩, True.intro⟩, step26309⟩, True.intro⟩, step26310⟩, step26311⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step5141 : Forces 13 101 7 [1,6,0,0,0,2,0,3,0,0,4,5] [] Required := by
  refine advance 0 2 ?_ step11958
  decide +kernel

theorem step5142 : Forces 13 101 7 [1,0,6,0,0,2,0,3,0,0,4,5] [] Required := by
  refine priced 10000 [(345,p 0x65931282649cc44d18831a3082),(517,p 0x6592d282649cc44d1883122082),(172,p 0x65525282241cc34910830e1882),(518,p 0x65325282241cc34910830e1882),(172,p 0x65325281e39cc34910830e1882)] ?_
  decide +kernel

theorem step5143 : Forces 13 101 7 [1,0,0,6,0,2,0,3,0,0,4,5] [] Required := by
  refine priced 40 [(1,p 0x65931282e59cc44829069a3082),(2,p 0x65931282649cc4472906922082),(2,p 0x65525282241cc3462904922082),(1,p 0x294a0a1082)] ?_
  decide +kernel

theorem step5144 : Forces 13 101 7 [1,0,0,0,6,2,0,3,0,0,4,5] [] Required := by
  refine priced 10001 [(426,p 0x65931282a49cc24e52269a3082),(212,p 0x65931282649cc24e51e6962882),(213,p 0x6592d282641cc20e51a58e1882),(213,p 0x65725282241cc20e51a38e1882),(1064,p 0xa52838a1082),(106,p 0xa1082)] ?_
  decide +kernel

theorem step5145 : Forces 13 101 7 [1,0,0,0,0,2,6,3,0,0,4,5] [] Required := by
  refine collision 6 8 10 12 9 ?_
  decide +kernel

theorem step5146 : Forces 13 101 7 [1,0,0,0,0,2,0,3,6,0,4,5] [] Required := by
  refine collision 7 9 10 12 9 ?_
  decide +kernel

theorem step5147 : Forces 13 101 7 [1,0,0,0,0,2,0,3,0,6,4,5] [] Required := by
  refine priced 6 [(1,p 0x2e5a5044839889a4922082)] ?_
  decide +kernel

theorem step1904 : Forces 13 101 6 [1,0,0,0,0,2,0,3,0,0,4,5] [] Required := by
  refine splitGap ?_ step5140 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5141⟩, step5142⟩, step5143⟩, step5144⟩, True.intro⟩, step5145⟩, True.intro⟩, step5146⟩, step5147⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step581 : Forces 13 101 5 [1,0,0,0,0,2,0,3,0,0,4,0] [] Required := by
  refine splitGap ?_ step1896 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1897⟩, step1898⟩, step1899⟩, step1900⟩, True.intro⟩, step1901⟩, True.intro⟩, step1902⟩, step1903⟩, True.intro⟩, step1904⟩
  decide +kernel

end Pure13L101
