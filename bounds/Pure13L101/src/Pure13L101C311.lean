import Pure13L101C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000
namespace Pure13L101
open SignedFrontier LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Golomb LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge

theorem step1942 : Forces 13 101 6 [1,0,0,0,0,2,0,0,4,0,3,0] [5] Required := by
  refine priced 18 [(1,p 0x64c62cc98a4994c939889e5962882),(1,p 0x64c62cc98a4934c839879a4922082),(1,p 0x19318b18a51344739869638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step1943 : Forces 13 101 6 [1,5,0,0,0,2,0,0,4,0,3,0] [] Required := by
  refine priced 10002 [(26,p 0x32631664c524cb259cc5513c718838c2),(394,p 0x32631664c524caa51cc4cf34618830c2),(394,p 0x32631664c524aa641cc3cd24418820c2),(315,p 0x32631664c5249a641cc3cd24418820c2),(26,p 0x3263165ca5249a241cc3c91c318818c2),(157,p 0x3263165ca52499e39cc3491c318818c2),(27,p 0x64c62cb94a4933c7398314a1c318818c2)] ?_
  decide +kernel

theorem step1944 : Forces 13 101 6 [1,0,5,0,0,2,0,0,4,0,3,0] [] Required := by
  refine priced 10002 [(156,p 0x32631664c524caa49cc4cd1883162882),(16,p 0x32631664c524ca649cc44d1883162882),(297,p 0x32631664c524ba649cc44d1883162882),(578,p 0x32631664c524aa649cc3cd1483122082),(109,p 0x32631664c5249a639cc3cb1483122082),(203,p 0x32631664c5249a639cc3cb10830e1882),(329,p 0x64c62c39ce14a50e1882)] ?_
  decide +kernel

theorem step1945 : Forces 13 101 6 [1,0,0,5,0,2,0,0,4,0,3,0] [] Required := by
  refine priced 10001 [(217,p 0x32631664c524caa51cc4c729079a3082),(218,p 0x32631664c524caa49cc4c729069a3082),(435,p 0x32631664c524aa649cc3c62904922082),(217,p 0x32631664c5249a641cc3c62904922082),(217,p 0xc98c5992d492678e730629438e1882),(435,p 0x318c0a1082)] ?_
  decide +kernel

theorem step1946 : Forces 13 101 6 [1,0,0,0,5,2,0,0,4,0,3,0] [] Required := by
  refine priced 10002 [(586,p 0x32631664c524ca649cc24e51e69a3082),(34,p 0x32631664c524ba241cc20e51a48e1882),(368,p 0x32631664b5249a241cc20e51a38e1882),(226,p 0x32631664b5249a239cc1ce51638e1882),(118,p 0x32631664b52499e39cc1ce51638e1882),(226,p 0x64c62c62944cf1ce61638e1882),(17,p 0x64c62c5a9444739c38a1082),(92,p 0x64c62c5a9421080a1082),(16,p 0x19318b0a1082)] ?_
  decide +kernel

theorem step1947 : Forces 13 101 6 [1,0,0,0,0,2,5,0,4,0,3,0] [] Required := by
  refine priced 9998 [(370,p 0x32631664c524c96838941899e6962882),(618,p 0x32631664c524992838941879a5922082),(123,p 0x19318b3262924c941c79a5922082),(247,p 0x19318b3262924c941c79648e1882),(123,p 0xc98c58529438a1082),(679,p 0x318c0a1082)] ?_
  decide +kernel

theorem step1948 : Forces 13 101 6 [1,0,0,0,0,2,0,5,4,0,3,0] [] Required := by
  refine priced 10001 [(217,p 0x32631664c524629054a39899e79a3082),(218,p 0x32631664c524629054939899e69a3082),(435,p 0x32631664c52452904c939879a4922082),(217,p 0x19318b3262924c839879a4922082),(217,p 0x19318b325a923c739869238e1882),(435,p 0x318c0a1082)] ?_
  decide +kernel

theorem step1949 : Forces 13 101 6 [1,0,0,0,0,2,0,0,4,5,3,0] [] Required := by
  refine priced 18 [(1,p 0x326316318a18c4994c939889e5962882),(1,p 0x326316318a18c4934c839879a4922082),(1,p 0x19318b18c51344739869638e1882),(6,p 0x6318)] ?_
  decide +kernel

theorem step5190 : Forces 13 101 7 [1,0,0,0,0,2,0,0,4,0,3,5] [6] Required := by
  refine priced 18 [(1,p 0xc98a4994c939889e5962882),(1,p 0xc98a4934c839879a4922082),(1,p 0x18a51344739869638e1882)] ?_
  decide +kernel

theorem step57669 : Forces 13 101 10 [1,6,0,0,0,2,0,0,4,0,3,5] [9] Required := by
  refine priced 18 [(1,p 0x64c524ca649cc44f2c518828c2),(1,p 0x64c5249a641cc3cd24418820c2),(1,p 0xc5289a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step109888 : Forces 13 101 11 [1,6,9,0,0,2,0,0,4,0,3,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step109889 : Forces 13 101 11 [1,6,9,10,0,2,0,0,4,0,3,5] [] Required := by
  refine priced 5000 [(128,p 0x1931493299273111ca40c51862883142),(385,p 0x64c524ba649cc3c62903146),(128,p 0x3262924d320e61e3148)] ?_
  decide +kernel

theorem step176691 : Forces 13 101 12 [1,6,9,0,10,2,0,0,4,0,3,5] [11] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step176692 : Forces 13 101 12 [1,6,9,11,10,2,0,0,4,0,3,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step406651 : Forces 13 101 15 [1,6,9,0,10,2,11,0,4,0,3,5] [14] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step406652 : Forces 13 101 15 [1,6,9,14,10,2,11,0,4,0,3,5] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step406653 : Forces 13 101 15 [1,6,9,0,10,2,11,14,4,0,3,5] [] Required := by
  refine priced 1 [(1,p 0xa5282108)] ?_
  decide +kernel

theorem step406654 : Forces 13 101 15 [1,6,9,0,10,2,11,0,4,14,3,5] [] Required := by
  refine priced 10002 [(1429,p 0x4c841c58841842082102),(2857,p 0x94202108)] ?_
  decide +kernel

theorem step354520 : Forces 13 101 14 [1,6,9,0,10,2,11,0,4,0,3,5] [] Required := by
  refine splitGap ?_ step406651 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step406652⟩, True.intro⟩, True.intro⟩, True.intro⟩, step406653⟩, True.intro⟩, step406654⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264543 : Forces 13 101 13 [1,6,9,0,10,2,11,0,4,0,3,5] [] Required := by
  refine advance 5 7 ?_ step354520
  decide +kernel

theorem step176693 : Forces 13 101 12 [1,6,9,0,10,2,11,0,4,0,3,5] [] Required := by
  refine advance 4 6 ?_ step264543
  decide +kernel

theorem step176694 : Forces 13 101 12 [1,6,9,0,10,2,0,11,4,0,3,5] [] Required := by
  refine collision 1 3 7 9 15 ?_
  decide +kernel

theorem step176695 : Forces 13 101 12 [1,6,9,0,10,2,0,0,4,11,3,5] [] Required := by
  refine collision 1 3 8 10 15 ?_
  decide +kernel

theorem step109890 : Forces 13 101 11 [1,6,9,0,10,2,0,0,4,0,3,5] [] Required := by
  refine splitGap ?_ step176691 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176692⟩, True.intro⟩, True.intro⟩, step176693⟩, step176694⟩, True.intro⟩, step176695⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109891 : Forces 13 101 11 [1,6,9,0,0,2,10,0,4,0,3,5] [] Required := by
  refine priced 6 [(1,p 0x193149264a0e25061e68841842082102)] ?_
  decide +kernel

theorem step109892 : Forces 13 101 11 [1,6,9,0,0,2,0,10,4,0,3,5] [] Required := by
  refine priced 10001 [(526,p 0x19314918a41528e62678c41862083102),(263,p 0x19314918a41324e61e68841842082102),(264,p 0x19314914a41324e61e68841842082102)] ?_
  decide +kernel

theorem step109893 : Forces 13 101 11 [1,6,9,0,0,2,0,0,4,10,3,5] [] Required := by
  refine priced 9997 [(45,p 0x6572ce62688e41862083102),(128,p 0x6572ce62288c41862083102),(45,p 0x65528e62278c41862083102),(21,p 0x65120e62278c41842082102),(12,p 0x65120e62268841842082102),(145,p 0x65120e61e68841842082102),(762,p 0x55120e61e68841842082102),(21,p 0x1544839879a2106),(157,p 0x55120e61e3108),(20,p 0x4d120e61e3108),(140,p 0x45120e61e3108),(66,p 0x45120e61a2108),(140,p 0x44f1ce61a2108)] ?_
  decide +kernel

theorem step57670 : Forces 13 101 10 [1,6,9,0,0,2,0,0,4,0,3,5] [] Required := by
  refine splitGap ?_ step109888 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109889⟩, step109890⟩, True.intro⟩, step109891⟩, step109892⟩, True.intro⟩, step109893⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57671 : Forces 13 101 10 [1,6,0,9,0,2,0,0,4,0,3,5] [] Required := by
  refine priced 4999 [(185,p 0x32629265324e622394834618830c2),(278,p 0x3262925d324e61e394824418820c2),(185,p 0x3262924d320e61e314824418820c2)] ?_
  decide +kernel

theorem step109894 : Forces 13 101 11 [1,6,0,0,9,2,0,0,4,0,3,5] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e610728f2c518828c2),(1,p 0x3262924d320e60e728d24418820c2),(1,p 0x314a2688e730b1c318818c2)] ?_
  decide +kernel

theorem step264544 : Forces 13 101 13 [1,6,10,0,9,2,0,0,4,0,3,5] [12] Required := by
  refine priced 18 [(1,p 0x19314932992730839478a41852082902),(1,p 0x19314926990730739468841842082102),(1,p 0x18a5134473982908)] ?_
  decide +kernel

theorem step264545 : Forces 13 101 13 [1,6,10,12,9,2,0,0,4,0,3,5] [] Required := by
  refine priced 18 [(1,p 0x19314932992730839439c8),(1,p 0xc98a4934c839839ca),(1,p 0xc5289a239cc)] ?_
  decide +kernel

theorem step354521 : Forces 13 101 14 [1,6,10,0,9,2,12,0,4,0,3,5] [13] Required := by
  refine priced 18 [(1,p 0xc98a499250712830841478a41852082902),(1,p 0x64c524992838841868841842082102),(1,p 0x62944c841c2908)] ?_
  decide +kernel

theorem step354522 : Forces 13 101 14 [1,6,10,13,9,2,12,0,4,0,3,5] [] Required := by
  refine collision 2 4 4 7 23 ?_
  decide +kernel

theorem step354523 : Forces 13 101 14 [1,6,10,0,9,2,12,13,4,0,3,5] [] Required := by
  refine collision 0 3 7 9 17 ?_
  decide +kernel

theorem step354524 : Forces 13 101 14 [1,6,10,0,9,2,12,0,4,13,3,5] [] Required := by
  refine collision 1 3 9 11 16 ?_
  decide +kernel

theorem step264546 : Forces 13 101 13 [1,6,10,0,9,2,12,0,4,0,3,5] [] Required := by
  refine splitGap ?_ step354521 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step354522⟩, True.intro⟩, True.intro⟩, True.intro⟩, step354523⟩, True.intro⟩, step354524⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step264547 : Forces 13 101 13 [1,6,10,0,9,2,0,12,4,0,3,5] [] Required := by
  refine collision 1 3 7 9 16 ?_
  decide +kernel

theorem step264548 : Forces 13 101 13 [1,6,10,0,9,2,0,0,4,12,3,5] [] Required := by
  refine collision 1 3 8 10 16 ?_
  decide +kernel

theorem step176696 : Forces 13 101 12 [1,6,10,0,9,2,0,0,4,0,3,5] [] Required := by
  refine splitGap ?_ step264544 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step264545⟩, True.intro⟩, True.intro⟩, step264546⟩, step264547⟩, True.intro⟩, step264548⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109895 : Forces 13 101 11 [1,6,10,0,9,2,0,0,4,0,3,5] [] Required := by
  refine advance 4 6 ?_ step176696
  decide +kernel

theorem step109896 : Forces 13 101 11 [1,6,0,10,9,2,0,0,4,0,3,5] [] Required := by
  refine priced 9998 [(517,p 0x19314932a92730939439c834618830c2),(345,p 0x19314932992730839439c82c518828c2),(172,p 0xc98a4933c739839ca24318818c2),(690,p 0xa52839ce)] ?_
  decide +kernel

theorem step109897 : Forces 13 101 11 [1,6,0,0,9,2,10,0,4,0,3,5] [] Required := by
  refine priced 9998 [(769,p 0x1931492a4a0e250610828f34418820c2),(769,p 0xc98a493250710830d24318818c2),(770,p 0x18c6)] ?_
  decide +kernel

theorem step109898 : Forces 13 101 11 [1,6,0,0,9,2,0,10,4,0,3,5] [] Required := by
  refine priced 10005 [(323,p 0x19314918a4172ce612729134618830c2),(645,p 0x19314918a41324e610728d34418820c2),(967,p 0x18c6)] ?_
  decide +kernel

theorem step109899 : Forces 13 101 11 [1,6,0,0,9,2,0,0,4,10,3,5] [] Required := by
  refine priced 10 [(2,p 0x4d11ce60e728d1c318818c2),(1,p 0x98e738b1c318818c2),(1,p 0x111ce71618c6),(1,p 0x4210)] ?_
  decide +kernel

theorem step57672 : Forces 13 101 10 [1,6,0,0,9,2,0,0,4,0,3,5] [] Required := by
  refine splitGap ?_ step109894 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step109895⟩, step109896⟩, True.intro⟩, True.intro⟩, step109897⟩, step109898⟩, True.intro⟩, step109899⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57673 : Forces 13 101 10 [1,6,0,0,0,2,9,0,4,0,3,5] [] Required := by
  refine priced 6 [(1,p 0x3262924c941c4a0c3cd24418820c2)] ?_
  decide +kernel

theorem step57674 : Forces 13 101 10 [1,6,0,0,0,2,0,9,4,0,3,5] [] Required := by
  refine priced 10002 [(354,p 0x32629231482649cc4cf34618830c2),(88,p 0x32629231482649cc44d34418820c2),(664,p 0x3262922d482649cc44d24418820c2),(89,p 0x3262922d482641cc34d24418820c2)] ?_
  decide +kernel

theorem step57675 : Forces 13 101 10 [1,6,0,0,0,2,0,0,4,9,3,5] [] Required := by
  refine priced 18 [(1,p 0xca649cc44f2c518828c2),(1,p 0x9a641cc3cd24418820c2),(1,p 0x9a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step26365 : Forces 13 101 9 [1,6,0,0,0,2,0,0,4,0,3,5] [] Required := by
  refine splitGap ?_ step57669 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, step57670⟩, step57671⟩, step57672⟩, True.intro⟩, step57673⟩, step57674⟩, True.intro⟩, step57675⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step11993 : Forces 13 101 8 [1,6,0,0,0,2,0,0,4,0,3,5] [] Required := by
  refine advance 10 12 ?_ step26365
  decide +kernel

theorem step5191 : Forces 13 101 7 [1,6,0,0,0,2,0,0,4,0,3,5] [] Required := by
  refine advance 0 2 ?_ step11993
  decide +kernel

theorem step5192 : Forces 13 101 7 [1,0,6,0,0,2,0,0,4,0,3,5] [] Required := by
  refine priced 10000 [(270,p 0x64c524caa51cc4cf18831a3082),(271,p 0x64c524aa649cc3cd1883122082),(270,p 0x64c524aa649cc3cd1483122082),(270,p 0x64c5249a649cc3cd1483122082),(541,p 0x1729492678e730d10840e1882)] ?_
  decide +kernel

theorem step5193 : Forces 13 101 7 [1,0,0,6,0,2,0,0,4,0,3,5] [] Required := by
  refine priced 8 [(1,p 0x64c524ba649cc3c72906922082),(1,p 0xa1082)] ?_
  decide +kernel

theorem step5194 : Forces 13 101 7 [1,0,0,0,6,2,0,0,4,0,3,5] [] Required := by
  refine collision 4 6 10 12 8 ?_
  decide +kernel

theorem step5195 : Forces 13 101 7 [1,0,0,0,0,2,6,0,4,0,3,5] [] Required := by
  refine collision 5 7 10 12 8 ?_
  decide +kernel

theorem step5196 : Forces 13 101 7 [1,0,0,0,0,2,0,6,4,0,3,5] [] Required := by
  refine priced 9999 [(833,p 0x64c52462904c939889e5962882),(278,p 0x64c52462904c939889a4922082),(278,p 0x739c38a1082)] ?_
  decide +kernel

theorem step5197 : Forces 13 101 7 [1,0,0,0,0,2,0,0,4,6,3,5] [] Required := by
  refine priced 18 [(1,p 0x194c939889e5962882),(1,p 0x134c839879a4922082),(1,p 0x1344739869638e1882)] ?_
  decide +kernel

theorem step1950 : Forces 13 101 6 [1,0,0,0,0,2,0,0,4,0,3,5] [] Required := by
  refine splitGap ?_ step5190 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step5191⟩, step5192⟩, step5193⟩, step5194⟩, True.intro⟩, step5195⟩, step5196⟩, True.intro⟩, step5197⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step600 : Forces 13 101 5 [1,0,0,0,0,2,0,0,4,0,3,0] [] Required := by
  refine splitGap ?_ step1942 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, step1943⟩, step1944⟩, step1945⟩, step1946⟩, True.intro⟩, step1947⟩, step1948⟩, True.intro⟩, step1949⟩, True.intro⟩, step1950⟩
  decide +kernel

theorem step601 : Forces 13 101 5 [1,0,0,0,0,2,0,0,0,4,3,0] [] Required := by
  refine priced 10 [(1,p 0x64c62c63145d544839879a4922082),(1,p 0x64c62c63145d544839879a48e1882)] ?_
  decide +kernel

theorem step1951 : Forces 13 101 6 [1,0,0,0,0,2,0,0,0,0,3,4] [5] Required := by
  refine priced 18 [(1,p 0x196594c939889e5962882),(1,p 0x196534c839879a4922082),(1,p 0x194d344739869638e1882)] ?_
  decide +kernel

theorem step26366 : Forces 13 101 9 [1,5,0,0,0,2,0,0,0,0,3,4] [8] Required := by
  refine priced 18 [(1,p 0xcb2ca649cc44f2c518828c2),(1,p 0xcb29a641cc3cd24418820c2),(1,p 0xca69a239cc34b1c318818c2)] ?_
  decide +kernel

theorem step57676 : Forces 13 101 10 [1,5,8,0,0,2,0,0,0,0,3,4] [9] Required := by
  refine priced 18 [(1,p 0x65965324e62278a41852082902),(1,p 0x6594d320e61e68841842082102),(1,p 0x6534d11ce61a2908)] ?_
  decide +kernel

theorem step57677 : Forces 13 101 10 [1,5,8,9,0,2,0,0,0,0,3,4] [] Required := by
  refine priced 10003 [(385,p 0x32cb299273111ca40c51862883142),(384,p 0x6574d120e61a3148),(1154,p 0x6554d120e61a2948)] ?_
  decide +kernel

theorem step57678 : Forces 13 101 10 [1,5,8,0,9,2,0,0,0,0,3,4] [] Required := by
  refine priced 10000 [(625,p 0x32cb2992730839468c41862083102),(937,p 0x174d13c73982108),(1563,p 0x154d13c73982108),(937,p 0xaa64210)] ?_
  decide +kernel

theorem step57679 : Forces 13 101 10 [1,5,8,0,0,2,9,0,0,0,3,4] [] Required := by
  refine priced 2 [(1,p 0x55321081a2108),(1,p 0x154c84202108)] ?_
  decide +kernel

theorem step109900 : Forces 13 101 11 [1,5,8,0,0,2,0,9,0,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32c98941324e62278a41852082902),(1,p 0x32c92941320e61e68841842082102),(1,p 0x3299294111ce61a2908)] ?_
  decide +kernel

theorem step109901 : Forces 13 101 11 [1,5,8,10,0,2,0,9,0,0,3,4] [] Required := by
  refine priced 8 [(1,p 0x32b92941120e61a3148),(1,p 0x32992941120e61a3148)] ?_
  decide +kernel

theorem step109902 : Forces 13 101 11 [1,5,8,0,10,2,0,9,0,0,3,4] [] Required := by
  refine priced 33 [(1,p 0x1964c4a0992730839478c41862083102),(1,p 0x1964b4a0992730839468c41862083102),(8,p 0x2e4a523c73982108)] ?_
  decide +kernel

theorem step109903 : Forces 13 101 11 [1,5,8,0,0,2,10,9,0,0,3,4] [] Required := by
  refine priced 4 [(1,p 0x194c94a06922106),(1,p 0x154c94a06922106)] ?_
  decide +kernel

theorem step176697 : Forces 13 101 12 [1,5,8,0,0,2,0,9,10,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step176698 : Forces 13 101 12 [1,5,8,11,0,2,0,9,10,0,3,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step176699 : Forces 13 101 12 [1,5,8,0,11,2,0,9,10,0,3,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step176700 : Forces 13 101 12 [1,5,8,0,0,2,11,9,10,0,3,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step176701 : Forces 13 101 12 [1,5,8,0,0,2,0,9,10,11,3,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step109904 : Forces 13 101 11 [1,5,8,0,0,2,0,9,10,0,3,4] [] Required := by
  refine splitGap ?_ step176697 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176698⟩, step176699⟩, True.intro⟩, step176700⟩, True.intro⟩, True.intro⟩, step176701⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109905 : Forces 13 101 11 [1,5,8,0,0,2,0,9,0,10,3,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step57680 : Forces 13 101 10 [1,5,8,0,0,2,0,9,0,0,3,4] [] Required := by
  refine splitGap ?_ step109900 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109901⟩, step109902⟩, True.intro⟩, step109903⟩, True.intro⟩, step109904⟩, step109905⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109906 : Forces 13 101 11 [1,5,8,0,0,2,0,0,9,0,3,4] [10] Required := by
  refine priced 18 [(1,p 0x32629265324e62278a41852082902),(1,p 0x3262924d320e61e68841842082102),(1,p 0x62944d11ce61a2908)] ?_
  decide +kernel

theorem step176702 : Forces 13 101 12 [1,5,8,10,0,2,0,0,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x1931493299273111ca40a51852882942),(1,p 0x3262924d320e61e3148),(1,p 0x62944d11ce61a2948)] ?_
  decide +kernel

theorem step176703 : Forces 13 101 12 [1,5,8,10,11,2,0,0,9,0,3,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step176704 : Forces 13 101 12 [1,5,8,10,0,2,11,0,9,0,3,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step264549 : Forces 13 101 13 [1,5,8,10,0,2,0,11,9,0,3,4] [12] Required := by
  refine priced 18 [(1,p 0xc98a48c52099273111ca40a51852882942),(1,p 0xc98a49320e61e3148),(1,p 0x18a5111ce61a2948)] ?_
  decide +kernel

theorem step264550 : Forces 13 101 13 [1,5,8,10,12,2,0,11,9,0,3,4] [] Required := by
  refine collision 0 3 4 6 14 ?_
  decide +kernel

theorem step264551 : Forces 13 101 13 [1,5,8,10,0,2,12,11,9,0,3,4] [] Required := by
  refine collision 1 4 6 8 23 ?_
  decide +kernel

theorem step264552 : Forces 13 101 13 [1,5,8,10,0,2,0,11,9,12,3,4] [] Required := by
  refine collision 0 4 8 11 24 ?_
  decide +kernel

theorem step176705 : Forces 13 101 12 [1,5,8,10,0,2,0,11,9,0,3,4] [] Required := by
  refine splitGap ?_ step264549 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step264550⟩, True.intro⟩, step264551⟩, True.intro⟩, True.intro⟩, step264552⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step176706 : Forces 13 101 12 [1,5,8,10,0,2,0,0,9,11,3,4] [] Required := by
  refine collision 2 4 9 12 18 ?_
  decide +kernel

theorem step109907 : Forces 13 101 11 [1,5,8,10,0,2,0,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step176702 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩, step176703⟩, True.intro⟩, step176704⟩, step176705⟩, True.intro⟩, step176706⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109908 : Forces 13 101 11 [1,5,8,0,10,2,0,0,9,0,3,4] [] Required := by
  refine priced 1 [(1,p 0x529444739c2108)] ?_
  decide +kernel

theorem step109909 : Forces 13 101 11 [1,5,8,0,0,2,10,0,9,0,3,4] [] Required := by
  refine priced 1 [(1,p 0x52942108162108)] ?_
  decide +kernel

theorem step176707 : Forces 13 101 12 [1,5,8,0,0,2,0,10,9,0,3,4] [11] Required := by
  refine priced 18 [(1,p 0x19314918a41324e62278a41852082902),(1,p 0xc98a49320e61e68841842082102),(1,p 0x18a5111ce61a2908)] ?_
  decide +kernel

theorem step176708 : Forces 13 101 12 [1,5,8,11,0,2,0,10,9,0,3,4] [] Required := by
  refine collision 2 4 7 9 19 ?_
  decide +kernel

theorem step176709 : Forces 13 101 12 [1,5,8,0,11,2,0,10,9,0,3,4] [] Required := by
  refine collision 1 3 4 6 13 ?_
  decide +kernel

theorem step176710 : Forces 13 101 12 [1,5,8,0,0,2,11,10,9,0,3,4] [] Required := by
  refine collision 1 3 5 7 13 ?_
  decide +kernel

theorem step176711 : Forces 13 101 12 [1,5,8,0,0,2,0,10,9,11,3,4] [] Required := by
  refine collision 0 3 9 11 14 ?_
  decide +kernel

theorem step109910 : Forces 13 101 11 [1,5,8,0,0,2,0,10,9,0,3,4] [] Required := by
  refine splitGap ?_ step176707 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step176708⟩, step176709⟩, True.intro⟩, step176710⟩, True.intro⟩, True.intro⟩, step176711⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step109911 : Forces 13 101 11 [1,5,8,0,0,2,0,0,9,10,3,4] [] Required := by
  refine collision 1 3 9 11 13 ?_
  decide +kernel

theorem step57681 : Forces 13 101 10 [1,5,8,0,0,2,0,0,9,0,3,4] [] Required := by
  refine splitGap ?_ step109906 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step109907⟩, step109908⟩, True.intro⟩, step109909⟩, step109910⟩, True.intro⟩, step109911⟩, True.intro⟩, True.intro⟩
  decide +kernel

theorem step57682 : Forces 13 101 10 [1,5,8,0,0,2,0,0,0,9,3,4] [] Required := by
  refine priced 10001 [(714,p 0x1955120e61a68841842082102),(715,p 0x5d33c73986922106),(2857,p 0x1344f1ce61a2108)] ?_
  decide +kernel

theorem step26367 : Forces 13 101 9 [1,5,8,0,0,2,0,0,0,0,3,4] [] Required := by
  refine splitGap ?_ step57676 ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨True.intro, True.intro⟩, True.intro⟩, True.intro⟩, step57677⟩, step57678⟩, True.intro⟩, step57679⟩, step57680⟩, step57681⟩, step57682⟩, True.intro⟩, True.intro⟩
  decide +kernel

end Pure13L101
